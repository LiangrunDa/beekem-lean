module

public import Proofs.BeeKEM.PPT.Frontier.Bounds
public import Proofs.BeeKEM.PPT.Frontier.Programs

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (Programs)
open Oracle

def atIndex {X : Nat → Type} (v : Programs X) (k : Nat) : Oracle.RandomBits.Unary.Tests X :=
  fun z ↦ v z k

def coinCount {X : Nat → Type} (v : Programs X) (a : Nat × Nat) : Nat := (v a.1 a.2).width

structure Reads {X : Nat → Type} (v : Programs X) (f : Nat → PPT.Reader) : Prop where
  count : ComputableInPolyTime (coinCount v) (encProd encUnary encUnary) encUnary
  body : ComputableInPolyTime (fun a ↦ f a.1.1.2 ((a.1.1.1,a.1.2),a.2))
    (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool

structure Sends {X : Nat → Type} (v : Programs X) (f : Nat → Prepare) (g : Nat → Finish) : Prop where
  count : ComputableInPolyTime (coinCount v) (encProd encUnary encUnary) encUnary
  prepare : ComputableInPolyTime (fun a ↦ f a.1.2 (a.1.1,a.2))
    (encProd (encProd encUnary encUnary) encBits) (encProd (encProd encBits encBits) encBits)
  finish : ComputableInPolyTime (fun a ↦ g a.1.2 (a.1.1,a.2))
    (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBool

variable {X : Nat → Type} {v : Programs X}

noncomputable def indexedStage (v : Programs X) (f : Nat → Prepare) (g : Nat → Finish)
    (z k : Nat) := stage (width (atIndex v k)) (f k) (g k) z

theorem Sends.time {f : Nat → Prepare} {g : Nat → Finish} (h : Sends v f g) :
    StageTime encBits (indexedStage v f g) :=
  ⟨prepare_time h.count h.prepare, h.finish.isPPTOn⟩

noncomputable def indexedRead (v : Programs X) (f : Nat → PPT.Reader)
    (z k : Nat) (x : Word) : ProbComp Bool :=
  (fun t ↦ f k ((z,x),t)) <$> BitString.sampleList (v z k).width

theorem Reads.time {f : Nat → PPT.Reader} (h : Reads v f) :
    IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBool
      (fun a ↦ indexedRead v f a.1.1 a.1.2 a.2) := by
  have hn : ComputableInPolyTime (fun a ↦ coinCount v a.1)
      (encProd (encProd encUnary encUnary) encBits) encUnary := h.count.comp (by fun_prop)
  exact IsPPTOn.of_seeded hn h.body

def Samplers (law : Bool → Nat → PMF Word) : Prop :=
  ∀ b, ∃ p, IsPPTOn encUnary encBits p ∧ ∀ z, ProbComp.eval (p z) = law b z

def Encryption (ok : Nat → Word → Bool) (law : Nat → Word → PMF Word) : Prop :=
  ∃ p : Nat → Word → ProbComp Word, IsPPT encBits p ∧ ∀ z x, ok z x = true → ProbComp.eval (p z x) = law z x

variable {q : Nat → Nat}

theorem read_uniform {Y : Bool → Nat → PMF Word} {f : Nat → PPT.Reader}
    (secure : ComputationallyIndistinguishable (Y true) (Y false)) (pq : PolyBound q)
    (sample : Samplers Y) (hf : Reads v f) :
    WindowSmall q (fun z k ↦
      |((Y true z).bind (readTest (width (atIndex v k)) (f k) z) true).toReal -
       ((Y false z).bind (readTest (width (atIndex v k)) (f k) z) true).toReal|) := by
  obtain ⟨bound,hb,le⟩ := clock pq
  obtain ⟨r,hr,eqr⟩ := sample true
  obtain ⟨s,hs,eqs⟩ := sample false
  have law : ComputationallyIndistinguishable (fun z ↦ ProbComp.eval (r z))
      (fun z ↦ ProbComp.eval (s z)) := by simpa only [eqr,eqs] using secure
  apply window_small (g := fun b z k ↦ (Y b z).bind (readTest (width (atIndex v k)) (f k) z)) le
  simpa only [ProbComp.eval_bind,eqr,eqs,indexedRead,ProbComp.eval_map,BitString.eval_sampleList,
    ← toss_eq] using! law.uniform_bound hr hs hb (indexedRead v f) hf.time

variable {P : Nat → Suite} {bits : Nat → Nat} {S : Setup P bits}

theorem stage_legal {E : CTEncoding P} {a : CipherTests P} {f : Prepare} {g : Finish}
    (ok : CipherCorrect S E a f g) (z : Nat) :
    Legal (valid S z) (stage (width a) f g z) := by
  intro p hp
  simp only [stage, ProbComp.eval_map, BitString.eval_sampleList, ← toss_eq, toss,
    PMF.map_comp, PMF.support_map] at hp
  obtain ⟨t,_,rfl⟩ := hp
  dsimp only [Function.comp,requestState]
  rw [ok.request]
  cases h : ((a z).read t).value with
  | none => simp [messages,h,valid_message]
  | some c => cases hc : c.value <;> simp [messages,h,hc,valid_message]

theorem send_uniform {E : CTEncoding P} {c : Programs (fun z ↦ Atomic.Cipher (P z))}
    {f : Nat → Prepare} {g : Nat → Finish} {send : Nat → Word → PMF Word}
    (secure : CPA (valid S) send) (pq : PolyBound q)
    (enc : Encryption (valid S) send) (hf : Sends c f g)
    (ok : ∀ k, CipherCorrect S E (atIndex c k) (f k) (g k)) :
    WindowSmall q (fun z k ↦
      |(lrGame (valid S) send (pick (width (atIndex c k)) (f k)) (answer (g k)) true z true).toReal -
       (lrGame (valid S) send (pick (width (atIndex c k)) (f k)) (answer (g k)) false z true).toReal|) := by
  obtain ⟨_,he,law⟩ := enc
  have u := cpa_uniform secure pq he law hf.time (fun z k ↦ stage_legal (ok k) z)
  simpa only [indexedStage,stage_law] using u

end Proofs.BeeKEM.Security.PPT.Frontier
