module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileShift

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

variable (P Q : α → Nat)

theorem compare (hw : 0 < w) (hd : 0 < d) (e : Nat)
    {u : ℝ} (hu : 0 ≤ u)
    (le : ∀ t, d*t < w → portion (below P t) - portion (below Q t) ≤ u) :
    average (survival w (d*e)) P - average (survival w (d*e)) Q ≤ u + 1/(2:ℝ)^e := by
  let A := survival w (d*e)
  let c := limit w d
  rw [expectation A P c,expectation A Q c,add_sub_add_comm,← sum_sub_distrib]
  apply add_le_add
  · calc
      _ ≤ ∑ t ∈ range c, (A t - A (t+1))*u := by
        apply sum_le_sum
        intro t ht
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left (le t ((lt_limit hw hd t).mp (mem_range.mp ht)))
        exact sub_nonneg.mpr (anti w _ (Nat.le_succ t))
      _ = (1-A c)*u := by rw [← sum_mul,sum_range_sub',show A 0 = 1 from survival_zero hw _]
      _ ≤ _ := mul_le_of_le_one_left hu (sub_le_self _ (nonneg ..))
  exact (sub_le_self _ (rest_nn _ _ _ _)).trans ((rest_le _ _ _ _).trans (small hw hd e))

def charge (N w n a b : Nat) := b*w + n*a*N

theorem as_fraction {N : Nat} (hN : 0 < N) (hw : 0 < w) (n a b : Nat) :
    (b:ℝ)/N+n*((a:ℝ)/w) = (charge N w n a b:ℝ)/(N*w) := by
  unfold charge
  push_cast
  field_simp

theorem coupled (pos : 0 < Fintype.card α) (hw : 0 < w) (hd : 0 < d) (e a b : Nat)
    (le : ∀ t, d*t < w → (yes (below P t)).card ≤ (yes (below Q (t+a))).card + b) :
    average (survival w (d*e)) P - average (survival w (d*e)) Q ≤
      (charge (Fintype.card α) w (d*e) a b : ℝ) / (Fintype.card α*w) + 1/(2:ℝ)^e := by
  rw [← as_fraction pos hw,add_right_comm]
  rw [← sub_add_sub_cancel _ (average (survival w (d*e)) (move Q a)) _]
  apply add_le_add _ (mean_change hw (d*e) a Q)
  apply compare P (move Q a) hw hd e (by positivity)
  intro t ht
  rw [below_move,sub_le_iff_le_add,portion,portion,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [add_comm]
  exact_mod_cast le t ht

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
