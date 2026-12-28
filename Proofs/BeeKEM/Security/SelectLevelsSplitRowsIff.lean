module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsMinimum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Prefixes

open Attention (noEdit)
open SplitRows (rowFee separation)
open LeafChoice (blocked)
open Names (untouched)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

def onEligible (d : Target.Selectors m q) (p r : PublicEvent m) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t,
    Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t → r z k t

def Frequent (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J : Limits, onEligible d p (census d J)

def Detects (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ D : IntervalBudget, onEligible d p fun z k t ↦
    Density.Dense (SplitRows.masks (m z) (q z) (height q z)) (D.amount z) k 0 (d z).2.2.1 t

def Cheap (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J : Limits, onEligible d p fun z k t ↦
    separation (Varying.positive q z) k (d z).2.2.1 t ≤ J.orders.amount z ∧
    SplitRows.minimum (Varying.positive q z) (d z).2.2.1 t ≤ J.rows.amount z

def Light (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ R, Cover.Logarithmic R ∧ onEligible d p fun z k t ↦
    SplitRows.load (Varying.positive q z) k (d z).2.2.1 t ≤ (R z : ℝ)

def multiply (D : IntervalBudget) {R : Nat → Nat} (poly : PolyBound R) (pos : ∀ z, 0 < R z) :
    IntervalBudget :=
  ⟨_,D.poly.mul poly,fun z ↦ Nat.mul_pos (D.pos z) (pos z)⟩

theorem frequent_iff (pm : PolyBound m) (pq : PolyBound q) :
    Frequent d p ↔ Detects d p := by
  constructor
  · rintro ⟨J,all⟩
    exact ⟨⟨_,rate_poly pm pq J,fun z ↦ SplitRows.rate_pos _ _ _ (J.orders.pos z) (J.rows.pos z)⟩,
      fun z k hk le t need ↦ SplitRows.enough_dense (Varying.positive q z) (all z k hk le t need)⟩
  rintro ⟨D,all⟩
  let L : IntervalBudget := ⟨_,(PolyBound.const 2).mul D.poly,fun z ↦
    Nat.mul_pos (by decide : 0 < 2) (D.pos z)⟩
  let B : IntervalBudget := ⟨_,Phase.Learning.BatchFit.Many.Meter.pow_poly L.poly 32,
    fun z ↦ pow_pos (L.pos z) _⟩
  exact ⟨⟨L,B⟩,fun z k hk le t need ↦ SplitRows.dense_enough need.2.1 (all z k hk le t need)⟩

theorem Frequent.common (ok : Frequent d p) (pm : PolyBound m) (pq : PolyBound q) :
    Admission.Common d p := by
  obtain ⟨J,all⟩ := ok
  exact (Admission.common_iff pm pq).mpr ⟨refs pm pq J,fun z k hk le t need ↦
    SplitRows.serve need.2.1 (J.orders.pos z) (J.rows.pos z) (all z k hk le t need)⟩

theorem Frequent.cheap (ok : Frequent d p) : Cheap d p := by
  obtain ⟨J,all⟩ := ok
  refine ⟨J,fun z k hk le t need ↦ ?_⟩
  have good := Retention.mandatory (Varying.positive q z)
    ((need.2.1.checked need.2.2.1).mpr need.2.2.2.2)
  have yes := all z k hk le t need
  exact ⟨SplitRows.separation_le good yes,SplitRows.minimum_le (Varying.positive q z) yes⟩

theorem cheap_iff (small : Light d p) : Cheap d p ↔ Frequent d p := by
  refine ⟨?_,Frequent.cheap⟩
  rintro ⟨J,all⟩
  obtain ⟨R,lg,lim⟩ := small
  let B := multiply J.rows (Cover.log_iff.mp lg) (fun _ ↦ by positivity)
  refine ⟨⟨J.orders,B⟩,fun z k hk le t need ↦ ?_⟩
  have good := Retention.mandatory (Varying.positive q z)
    ((need.2.1.checked need.2.2.1).mpr need.2.2.2.2)
  obtain ⟨sep,low⟩ := all z k hk le t need
  have bound := (SplitRows.minimum_upper (lim z k hk le t need)).trans (Nat.mul_le_mul_right _ low)
  exact (SplitRows.enough_iff good bound).mpr sep

end Prefixes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
