module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileSum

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

variable (T : Bool → α → Nat)

def radius (w d : Nat) := (range (limit w d)).sup (fun a ↦ distance (fun b ↦ below (T b) a))

noncomputable def gap (w d : Nat) : ℝ := radius T w d / (Fintype.card α : ℝ)

theorem partial_gap (w d : Nat) (a : Nat) (ha : a ∈ range (limit w d)) :
    |portion (below (T true) a) - portion (below (T false) a)| ≤ gap T w d := by
  change |margin (fun b ↦ below (T b) a)| ≤ _
  rw [Tally.abs_formula]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (le_sup (f := fun i ↦ distance (fun b ↦ below (T b) i)) ha)

theorem bounded (hw : 0 < w) (hd : 0 < d) (e : Nat) :
    |diff (fun b ↦ average (survival w (d*e)) (T b))| ≤ gap T w d + 1/(2:ℝ)^e := by
  let A := survival w (d*e)
  let a := limit w d
  let B := fun b i ↦ portion (below (T b) i)
  have bound : |∑ i ∈ range a, (A i - A (i+1)) * (B true i - B false i)| ≤ gap T w d := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ range a, (A i - A (i+1)) * gap T w d := by
        apply sum_le_sum
        intro i hi
        have nn : 0 ≤ A i - A (i+1) := sub_nonneg.mpr (anti w _ (Nat.le_succ i))
        rw [abs_mul,abs_of_nonneg nn]
        exact mul_le_mul_of_nonneg_left (partial_gap T w d i hi) nn
      _ = (1 - A a) * gap T w d := by
        rw [← sum_mul,sum_range_sub',show A 0 = 1 from survival_zero hw _]
      _ ≤ _ := mul_le_of_le_one_left (by unfold gap; positivity) (sub_le_self _ (nonneg ..))
  have tail : |rest A (T true) a - rest A (T false) a| ≤ 1 / (2:ℝ)^e := by
    apply le_trans _ (small hw hd e)
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ (rest_nn _ _ _ _)).trans (rest_le _ _ _ _),
      (sub_le_self _ (rest_nn _ _ _ _)).trans (rest_le _ _ _ _)⟩
  rw [diff,expectation A (T true) a,expectation A (T false) a,add_sub_add_comm,← sum_sub_distrib]
  simp only [← mul_sub]
  exact (abs_add_le _ _).trans (add_le_add bound tail)

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
