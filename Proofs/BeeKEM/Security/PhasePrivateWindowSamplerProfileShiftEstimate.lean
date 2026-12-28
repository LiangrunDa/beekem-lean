module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileShiftBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

namespace Profile

open Lottery.Retry (hits misses failed)
open Finset
open Tally (yes portion margin distance)
open scoped ENNReal

variable {w n d e : Nat}

variable {α : Type} [Fintype α]

namespace Shift

variable (R : Nat → Bool → α → Bool) (T : Bool → α → Nat)

def Fits (w d e z i : Nat) (v : Bool) : Prop :=
  ∃ a b, z^i * charge (Fintype.card α) w (d*e) a b ≤ Fintype.card α * w ∧
    ∀ t, d*t < w → t+a < w → (yes (R t v)).card ≤ (yes (R (t+a) (!v))).card + b

def turn (v : Bool) (c : Amount) : Amount := fun z k ↦ if v then -c z k else c z k

def bias (v : Bool) (x : ℝ) := if v then x else -x

theorem bias_diff (v : Bool) (p : Bool → ℝ) : bias v (diff p) = p v - p (!v) := by
  cases v <;> simp [bias,diff]

theorem estimate (hw : 0 < w) (hd : 0 < d) (pos : 0 < Fintype.card α)
    (eqv : ∀ t, t < w → R t = fun b ↦ below (T b) t) (ub : ∀ b u, T b u ≤ w)
    (e z i : Nat) (v : Bool) (fit : Fits R w d e z i v) :
    (z:ℝ)^i * (bias v (diff (fun b ↦ average (survival w (d*e)) (T b))) - 1/(2:ℝ)^e) ≤ 1 := by
  obtain ⟨a,b,fee,h⟩ := fit
  have le (t : Nat) (ht : d*t < w) :
      (yes (below (T v) t)).card ≤ (yes (below (T (!v)) (t+a))).card + b := by
    by_cases lt : t+a < w
    · have fst := ((lt_limit hw hd t).mpr ht).trans_le (limit_le hw d)
      simpa only [eqv t fst,eqv (t+a) lt] using h t ht lt
    have top : yes (below (T (!v)) (t+a)) = univ := by
      ext u
      simp [yes,below,(ub (!v) u).trans (le_of_not_gt lt)]
    rw [top]
    exact (card_le_univ _).trans (by simp)
  rw [bias_diff]
  have h₁ := coupled _ _ pos hw hd e a b le
  apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h₁) (by positivity : 0 ≤ (z:ℝ)^i)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast fee

theorem turn_close {x y : Amount} (v : Bool) (h : Residual.Close x y) :
    Residual.Close (turn v x) (turn v y) := by
  cases v
  · exact h
  simpa only [Residual.Close,turn,ite_true,neg_sub_neg] using h.symm

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
