module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileFamily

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

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem balanced_zero : BalancedOn C (fun _ ↦ 0) d p ↔ AffordableOn C (fun _ ↦ 0) d p :=
  ⟨fun ok ↦ ok.adjustable.zero,fun ok ↦ ok.balanced pm pq⟩

theorem adjustable_zero : AdjustableOn C (fun _ ↦ 0) d p ↔ BalancedOn C (fun _ ↦ 0) d p :=
  ⟨fun ok ↦ (balanced_zero pm pq).mpr ok.zero,BalancedOn.adjustable⟩

theorem BalancedOn.fixed (ok : BalancedOn C (fun _ ↦ 0) d p) : Fixed d p := by
  obtain ⟨B,poly,pos,all⟩ := ok.adjustable.zero
  exact fixed_iff.mpr ⟨_,all_of_bill pm pq poly pos all⟩

variable (D : EditBudget q R)
include D

theorem balanced_iff : BalancedOn C R d p ↔ AffordableOn C R d p :=
  ⟨fun ok ↦ ok.adjustable.edits pm pq D,fun ok ↦ ok.balanced pm pq⟩

theorem adjustable_iff : AdjustableOn C R d p ↔ BalancedOn C R d p :=
  ⟨fun ok ↦ (balanced_iff pm pq D).mpr (ok.edits pm pq D),BalancedOn.adjustable⟩

theorem AdjustableOn.common (ok : AdjustableOn C R d p) : Common d p := by
  obtain ⟨B,poly,pos,all⟩ := ok.edits pm pq D
  exact common_of_bill pm pq D poly pos all

theorem BalancedOn.common (ok : BalancedOn C R d p) : Common d p :=
  ok.adjustable.common pm pq D

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
