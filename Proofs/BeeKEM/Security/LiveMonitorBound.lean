module

public import Proofs.BeeKEM.Security.LivePrefixSafe
public import Proofs.BeeKEM.Security.GameSandwich

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Monitor

open List MeasureTheory
open scoped ENNReal

variable {U Ω S R : Type} {k : Nat} {t : Transcript U} {v : Bool → Transcript U}

def Outcome (t : Transcript U) (v : Bool → Transcript U) : Prop :=
  (∀ b, v b = t) ∨
    ((v true).log <+: t.log ∧ (v true).log.length < t.log.length ∧
      (v true).guess = true ∧ v false = {v true with guess := false})

theorem Outcome.record (result : Outcome t v) (r : Request U) (a : Answer S R) :
    Outcome (t.record r a) (fun b ↦ (v b).record r a) := by
  rcases result with result | ⟨pre,size,one,zero⟩
  · exact .inl fun b ↦ congrArg (fun t ↦ Transcript.record t r a) (result b)
  · refine .inr ⟨?_,Nat.succ_lt_succ size,one,?_⟩
    · obtain ⟨tail,eq⟩ := pre
      exact ⟨tail,congrArg (List.cons (r.record a)) eq⟩
    · exact congrArg (fun t ↦ Transcript.record t r a) zero

def Early (k : Nat) (t a : Transcript U) : Prop :=
  a.log.length < t.log.length ∧ BeePred a.dag k a.log

theorem Outcome.bounds (result : Outcome t v)
    (safe : (v true).log <+: t.log → BeePred t.dag k t.log →
      BeePred (v true).dag k (v true).log) :
    (Game.Accept k true (v false) → Game.Accept k true t) ∧
    (Game.Accept k true t → Game.Accept k true (v true)) := by
  rcases result with result | ⟨pre,_,one,zero⟩
  · rw [result,result]
    exact ⟨id,id⟩
  · refine ⟨?_,fun win ↦ ⟨safe pre win.1,one⟩⟩
    rw [zero]
    exact fun win ↦ (Bool.false_ne_true win.2).elim

theorem Outcome.unchanged (result : Outcome t v)
    (safe : (v true).log <+: t.log → BeePred t.dag k t.log →
      BeePred (v true).dag k (v true).log)
    (late : ¬ Early k t (v true)) (b : Bool) :
    Game.Accept k true (v b) ↔ Game.Accept k true t := by
  rcases result with result | ⟨pre,size,_,zero⟩
  · rw [result]
  have bad : ¬ BeePred (v true).dag k (v true).log := fun ok ↦ late ⟨size,ok⟩
  refine ⟨fun w ↦ ?_,fun w ↦ (bad (safe pre w.1)).elim⟩
  cases b with
  | true => exact (bad w.1).elim
  | false => rw [zero] at w; exact (bad w.1).elim

theorem Outcome.early_iff (result : Outcome t v) :
    Early k t (v true) ↔ Game.Accept k true (v true) ∧ ¬ Game.Accept k true (v false) := by
  rcases result with result | ⟨_,size,one,zero⟩
  · rw [result,result]
    simp [Early]
  · rw [zero]
    simp [Early,Game.Accept,one,size]

variable (G : Game U Ω S R) (A : Game.Player U R) (B : Bool → Game.Player U R) (k : Nat)

def exception : Set Ω := {x | Early k (G.run A k (fun _ ↦ false) x)
  (G.run (B true) k (fun _ ↦ false) x)}

def Keeps : Prop :=
  ∀ b x, let w : Nat → Bool := fun _ ↦ b
         let t := G.run A k w x
         let v := G.run (B true) k w x
         v.log <+: t.log → BeePred t.dag k t.log → BeePred v.dag k v.log

def Stops : Prop :=
  ∀ b x, Outcome (G.run A k (fun _ ↦ b) x) (fun a ↦ G.run (B a) k (fun _ ↦ b) x)

theorem sandwich (cut : Stops G A B k) (stable : Keeps G A B k) :
    G.Sandwich A B k (exception G A B k) :=
  ⟨fun x ↦ ((cut true x).bounds (stable true x)).1,
   fun x ↦ ((cut true x).bounds (stable true x)).2,
   fun b x miss ↦ (cut false x).unchanged (stable false x) miss b⟩

theorem ki [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (cut : Stops G A B k) (stable : Keeps G A B k) :
    G.ki μ A k ≤ max (G.ki μ (B false) k) (G.ki μ (B true) k) +
      μ.real (exception G A B k) :=
  (sandwich G A B k cut stable).ki μ

end Proofs.BeeKEM.Security.Live.Monitor
