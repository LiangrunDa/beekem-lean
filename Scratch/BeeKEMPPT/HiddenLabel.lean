import Scratch.BeeKEMPPT.KernelScore
import Scratch.BeeKEMPPT.Research.fresh_machine.Trained

noncomputable section
namespace JointRows.Bee.Hidden

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open PairKernel Finset
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

def patch (k u : W) : W :=
  if u.isEmpty then [] else (k.headD false :: u.tail)

def aux : Sample := fun b v ↦ do
  let q ← gen p v.1
  let t ← BitString.sampleList (bits v.1)
  let u ← BitString.sampleList (bits v.1)
  let a := left (left (right v.2))
  return pair q.1 (patch (if b then p.program.share (v.1,a,q.2) else t) u)

theorem readyAux : Ready (aux p) := by
  have hg := p.good.time.pair
  have hp := p.size.pairs
  have hn := p.size.secret
  have hs := p.good.time.share
  intro b
  cases b <;> realize_ppt [aux,gen,patch]

def localTest (d : Reader) (z : ℕ) (x : W) : ProbComp Bool := do
  let a := right (left x)
  let f ← gen p z
  let m ← gen p z
  let coin ← BitString.sampleList (S.coins z).length
  let c := p.program.encrypt (((z,m.2),p.program.share (z,a,f.2)),coin)
  let u ← BitString.sampleList (bits z)
  d ((z,pair m.1 (pair (pair a f.1) c)),pair (left (left x)) (patch (right x) u))

theorem localFast (d : Reader) (hd : Fast d) : IsPPT encBool (localTest p d) := by
  have hg := p.good.time.pair
  have hp := p.size.pairs
  have hn := p.size.secret
  have hs := p.good.time.share
  have he := p.good.time.encrypt
  have hc := p.size.coins
  unfold Fast at hd
  realize_ppt [localTest,gen,patch]

def opposite (z : ℕ) : PMF Row :=
  ProbComp.eval do
    let a ← gen p z
    let f ← gen p z
    let m ← gen p z
    let u ← BitString.sampleList (S.coins z).length
    let k := p.program.share (z,a.1,f.2)
    return (a,f.1,m.1,p.program.encrypt (((z,m.2),k),u))

theorem is_pair (z : ℕ) {a : W × W} (h : a ∈ (ProbComp.eval (gen p z)).support) :
    ∃ t : Fin (S.pairs z).length → Bool, a = p.program.pair (z,List.ofFn t) := by
  simp only [gen,ProbComp.eval_bind,ProbComp.eval_pure,BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_map,Function.comp_def,
    PMF.mem_support_bind_iff,PMF.mem_support_pure_iff] at h
  obtain ⟨t,_,h⟩ := h
  exact ⟨t,h⟩

theorem swap_key (z : ℕ) {a f : W × W} (ha : a ∈ (ProbComp.eval (gen p z)).support)
    (hf : f ∈ (ProbComp.eval (gen p z)).support) :
    p.program.share (z, f.1, a.2) = p.program.share (z, a.1, f.2) := by
  obtain ⟨s,rfl⟩ := is_pair p z ha
  obtain ⟨t,rfl⟩ := is_pair p z hf
  exact honest_share p z t s

theorem opposite_eq (z : ℕ) : rows p z = opposite p z := by
  simp only [rows,opposite,ProbComp.eval_bind,ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun a ha ↦ ?_
  refine PMF.bind_congr_on_support _ _ _ fun f hf ↦ ?_
  rw [swap_key p z ha hf]

private theorem asPair (x y : W) : frame (x,y) = pair x y := rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem localRate (d : Reader) (b : Bool) (z : ℕ) :
    read (S := S) (w := w) b (localTest p d) z = rate (rows p) seen (aux p) d b z := by
  unfold Bee.read rate
  rw [← sample_key frame p.good.keys p.good.share, opposite_eq]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, asPair, left_pair, right_pair,
    localTest, opposite, seen, gen, aux, trial, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.pure_bind]
  pmf_swap

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem aux_secure (hk : HKR S w) : Secure (rows p) seen (aux p) := by
  intro d hd
  have h : Negligible fun z ↦ Game.advantage
      (read (S := S) (w := w) true (localTest p d) z)
      (read (S := S) (w := w) false (localTest p d) z) :=
    hk _ (localFast p d hd)
  simp_rw [localRate] at h
  exact h

end JointRows.Bee.Hidden
