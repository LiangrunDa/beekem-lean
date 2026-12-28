module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileLight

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

namespace Admission

open Replay.Mixed (Seed)
open Neighborhood (Coord)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m} {C : References m q}

def Sizes (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ r V : Nat → Nat, Cover.Logarithmic r ∧ PolyBound V ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t,
      Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t →
        TracePlan.count (Varying.positive q z) (d z).2.2.1 t ≤ r z ∧
        TracePlan.volume (Varying.positive q z) (d z).2.2.1 t ≤ V z

theorem sizes_iff : Sizes d p ↔ Ancestors d p := by
  constructor
  · rintro ⟨r,V,log,poly,all⟩
    refine ⟨_,(Cover.log_iff.mp log).mul poly,fun z k hk le t need ↦ ?_⟩
    obtain ⟨few,size⟩ := all z k hk le t need
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) few) size
  rintro ⟨B,poly,all⟩
  refine ⟨fun z ↦ Nat.log 2 (B z+1),B,Cover.log_iff.mpr ?_,poly,fun z k hk le t need ↦ ?_⟩
  · obtain ⟨c,l,cap⟩ := poly.add (PolyBound.const 1)
    exact ⟨c,l,fun z hz ↦ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)).trans (cap z hz)⟩
  have cost := all z k hk le t need
  unfold Intervals.minimum at cost
  have pos : 0 < TracePlan.volume (Varying.positive q z) (d z).2.2.1 t :=
    Intervals.volume_pos (T := Cover.touched (d z).2.2.1 t.log)
      (M := TracePlan.required (Varying.positive q z) (d z).2.2.1 t)
  exact ⟨Nat.le_log_of_pow_le (by decide)
    ((Nat.le_mul_of_pos_right _ pos).trans (cost.trans (Nat.le_succ _))),
    (Nat.le_mul_of_pos_left _ (by positivity)).trans cost⟩

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem sizes_zero (light : Light d p) :
    Sizes d p ↔ BalancedOn (IntervalBudget.flatRefs m pq) (fun _ ↦ 0) d p :=
  sizes_iff.trans ⟨fun ok ↦ (ok.affordable pq light _).balanced pm pq,
    fun ok ↦ ok.adjustable.ancestors_zero⟩

theorem sizes_balanced (D : EditBudget q R) (light : Light d p) :
    Sizes d p ↔ BalancedOn (IntervalBudget.flatRefs m pq) R d p :=
  sizes_iff.trans ⟨fun ok ↦ (ok.affordable pq light _).balanced pm pq,
    fun ok ↦ ok.adjustable.ancestors pm pq D⟩

theorem sizes_adjustable (D : EditBudget q R) (light : Light d p) :
    Sizes d p ↔ ∃ C : References m q, AdjustableOn C R d p :=
  ⟨fun sizes ↦ ⟨_,((sizes_balanced pm pq D light).mp sizes).adjustable⟩,by
    rintro ⟨C,ok⟩
    exact sizes_iff.mpr (ok.ancestors pm pq D)⟩

theorem Sizes.common (sizes : Sizes d p) (light : Light d p) : Common d p :=
  (common_iff pm pq).mpr (((sizes_zero pm pq light).mp sizes).fixed pm pq)

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
