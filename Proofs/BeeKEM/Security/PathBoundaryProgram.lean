module

public import Proofs.BeeKEM.Security.PathBoundary

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Boundary

open MeasureTheory IdealSecret
open scoped ENNReal

variable {P : Suite} {W : Type} {n h N : Nat}

namespace Source

variable (J : Source P W h N) (i : Fin h) {Y : Type}
    (H : HKR P (Pool.Private P W n h N × Y)) (E : CPA P (Pool.Private P W n h N × Y))

def hk : HKR P (Pool.Private P W n h N × Y) where
  count := H.count
  finish s p c r := if i.val < J.depth then H.finish (J.localTape s) p c r else false

def se : CPA P (Pool.Private P W n h N × Y) where
  count := E.count
  choose s p b := E.choose (J.localTape s) p b
  finish s p c := if i.val < J.depth then E.finish (J.localTape s) p c else false

theorem hk_count : (J.hk i H).count = H.count := rfl

theorem se_count : (J.se i E).count = E.count := rfl

theorem legal {len : P.SK → Nat} (same : E.EqualLength len) : (J.se i E).EqualLength len :=
  fun s p ↦ same (J.localTape s) p

theorem hk_run (live : i.val < J.depth) (b : Bool) (t : Tape P _ H.count) :
    (J.hk i H).run b t = H.run b (J.trial t) := by
  exact ite_eq_left live

theorem se_run (live : i.val < J.depth) (b : Bool) (t : Tape P _ E.count) :
    (J.se i E).run b t = E.run b (J.trial t) := by
  exact ite_eq_left live

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] [MeasurableSpace Y]
    (μ : ∀ c, Measure (Tape P (Pool.Private P W n h N × Y) c))

theorem hk_idle (off : J.depth ≤ i.val) : diff (hkr μ (J.hk i H)) = 0 := by
  have eq (b : Bool) (t : Tape P _ (J.hk i H).count) : (J.hk i H).run b t = false :=
    ite_eq_right (not_lt.mpr off)
  simp only [diff,hkr,eq,sub_self]

theorem se_idle (off : J.depth ≤ i.val) : diff (cpa μ (J.se i E)) = 0 := by
  have eq (b : Bool) (t : Tape P _ (J.se i E).count) : (J.se i E).run b t = false :=
    ite_eq_right (not_lt.mpr off)
  simp only [diff,cpa,eq,sub_self]

end Source

theorem clip_sum (f : Nat → ℝ) (c : Nat) (g : Fin h → ℝ)
    (step : ∀ i, i.val < c → f i.val - f (i.val+1) = g i)
    (off : ∀ i, c ≤ i.val → g i = 0) :
    f 0 - f (min h c) = ∑ i, g i := by
  have t := Finset.sum_range_sub' (fun j ↦ f (min j c)) h
  rw [Nat.zero_min,← Fin.sum_univ_eq_sum_range] at t
  rw [← t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases active : i.val < c
  · rw [min_eq_left active.le,min_eq_left active]
    exact step i active
  · have le := not_lt.mp active
    rw [min_eq_right le,min_eq_right (le.trans (Nat.le_succ _)),sub_self,off i le]

end Proofs.BeeKEM.Security.Batch.Path.Boundary
