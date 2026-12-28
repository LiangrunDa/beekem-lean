module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfile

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

def below (T : α → Nat) (a : Nat) (u : α) := decide (T u ≤ a)

noncomputable def average (A : Nat → ℝ) (T : α → Nat) :=
  (∑ u, A (T u)) / Fintype.card α

noncomputable def rest (A : Nat → ℝ) (T : α → Nat) (b : Nat) :=
  (∑ u, A (max (T u) b)) / Fintype.card α

theorem telescope (A : Nat → ℝ) (t b : Nat) :
    A t = (∑ a ∈ range b, (A a - A (a+1)) * (if t ≤ a then 1 else 0)) + A (max t b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,add_assoc]
    by_cases le : t ≤ b
    · rw [ite_eq_left le, mul_one,max_eq_right (Nat.le_succ_of_le le),sub_add_cancel]
      rwa [max_eq_right le] at ih
    rw [ite_eq_right le,mul_zero,zero_add,max_eq_left (Nat.lt_of_not_ge le)]
    rwa [max_eq_left (Nat.lt_of_not_ge le).le] at ih

theorem expectation (A : Nat → ℝ) (T : α → Nat) (b : Nat) :
    average A T =
    (∑ a ∈ range b, (A a - A (a+1)) * portion (below T a)) + rest A T b := by
  unfold average rest
  conv_lhs =>
    arg 1
    enter [2,u]
    rw [telescope A (T u) b]
  rw [sum_add_distrib,add_div,sum_comm,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← mul_sum,mul_div_assoc]
  simp only [portion,yes,below,decide_eq_true_eq,natCast_card_filter]

theorem rest_le (T : α → Nat) (w n b : Nat) :
    rest (survival w n) T b ≤ survival w n b := by
  have upper := sum_le_sum (s := univ) (fun u _ ↦ anti w n (le_max_right (T u) b))
  rw [sum_const,card_univ,nsmul_eq_mul] at upper
  by_cases pos : 0 < Fintype.card α
  · rw [rest,div_le_iff₀ (by positivity),mul_comm]
    exact upper
  have empty := Nat.eq_zero_of_not_pos pos
  simpa only [rest,empty,Nat.cast_zero,div_zero] using nonneg w n b

theorem rest_nn (T : α → Nat) (w n b : Nat) :
    0 ≤ rest (survival w n) T b :=
  div_nonneg (sum_nonneg (fun _ _ ↦ nonneg ..)) (by positivity)

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
