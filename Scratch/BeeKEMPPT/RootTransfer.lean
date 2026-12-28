import Scratch.BeeKEMPPT.ConditionalHKR
import CslibFrontier.Tactic.RealizePPT

noncomputable section
namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.RootScope

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean mean_const)
open Lottery.AddressSampler (rank)
open ConditionalHKR (tape trial gap energy conditional_square)
open Copies (pairAt toss_mean)
open Tally (point)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
  (p : Inputs S W m q r)

private theorem average_sq {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (mean f)^2 ≤ mean fun i ↦ (f i)^2 := by
  let a := mean f
  have pos : 0 ≤ mean fun i ↦ (f i - a)^2 := by
    unfold mean
    positivity
  have expand : (mean fun i ↦ (f i - a)^2) =
      (mean fun i ↦ (f i)^2) - 2 * mean f * a + mean (fun _ : Fin n ↦ a^2) := by
    simp only [mean,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum]
    ring
  rw [expand,mean_const hn] at pos
  unfold a at pos
  linarith

theorem average_energy (S : Setup P bits) (W : Wire P) (f : PPT.Reader) (z : ℕ) :
    (mean fun i ↦ mean fun a : Fin (2 ^ bits z) ↦ gap S W f z i (tape a)) ^ 2 ≤
      energy S W bits f z := by
  refine (average_sq (by positivity) _).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun _ _ ↦ average_sq (by positivity) _

def localAverage (f : PPT.Reader) (b : Bool) (z : ℕ) (x : Word) : ProbComp Bool := do
  let t ← BitString.sampleList (S.pairs z).length
  let u ← BitString.sampleList (bits z)
  let y := p.program.pair (z,t)
  let v := if b then p.program.share (z,left x,y.2) else u
  return f ((z,pair (pair (left x) y.1) v),right x)

theorem fast (f : PPT.Reader) (hf : ConditionalHKR.Fast f) (b : Bool) :
    IsPPT encBool (localAverage p f b) := by
  have hp := p.size.pairs
  have hn := p.size.secret
  have ht := p.good.time.pair
  have hs := p.good.time.share
  unfold ConditionalHKR.Fast at hf
  cases b <;> realize_ppt [localAverage]

def value (f : PPT.Reader) (t b : Bool) (z : ℕ) : ℝ :=
  ((drawRoot S p.program t z >>= localAverage p f b z).eval true).toReal

theorem expand (f : PPT.Reader) (t b : Bool) (z : ℕ) :
    value p f t b z =
      mean fun i ↦ mean fun a : Fin (2 ^ bits z) ↦ mean fun j ↦ mean fun k ↦
        point (trial S W f z i
          (if t then message S z (pairAt S z i).2 else tape a) b j k) := by
  simp only [value, ProbComp.eval_bind, draw_root_law, sampleRoot, PMF.bind_bind, PMF.bind_map,
    Function.comp_apply, localAverage, BitString.eval_sampleList, ← toss_eq, ProbComp.eval_pure,
    toss_mean, p.good.keys z, p.good.share z, left, right, unpair_frame, trial, pair, ConditionalHKR.tape, point,
    PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_one,
    Bool.true_eq]
  rfl

theorem average_gap (f : PPT.Reader) (t : Bool) (z : ℕ) :
    value p f t true z - value p f t false z =
      mean fun i ↦ mean fun a : Fin (2 ^ bits z) ↦ gap S W f z i
        (if t then message S z (pairAt S z i).2 else tape a) := by
  rw [expand,expand]
  simp only [mean,gap,Finset.sum_sub_distrib,sub_div]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

omit [∀ z, MeasurableSingletonClass (P z).DK] in
theorem transfer (out : Root S W) (f : PPT.Reader) (hf : ConditionalHKR.Fast f) (b : Bool) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z, (ε z : ℝ) = |value p f true b z - value p f false b z| := by
  refine ⟨_,out _ (fast p f hf b),?_⟩
  intro z
  have eq (t : Bool) : rootLaw S (W.rootInput bits frame) t z =
      ProbComp.eval (drawRoot S p.program t z) :=
    ((draw_root_law S p.program t z).trans (sample_root frame p.good.keys t z)).symm
  simp only [Cslib.Crypto.Game.coe_advantage,Cslib.Crypto.Game.coe_succProbability,
    distinguishingGame_eq_bind,eq,value,ProbComp.eval_bind,PMF.monad_bind_eq_bind]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.RootScope
