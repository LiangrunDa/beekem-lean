module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileSizes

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

def Radius (q R : Nat → Nat) := R = (fun _ ↦ 0) ∨ Nonempty (EditBudget q R)

def Sampled (d : Target.Selectors m q) (low : PublicEvent m → Prop) :=
  ∃ C R p, Radius q R ∧ AdjustableOn C R d p ∧ low (exceptFor p)

variable {low : PublicEvent m → Prop} (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem Radius.iff_balanced (r : Radius q R) :
    AdjustableOn C R d p ↔ BalancedOn C R d p := by
  rcases r with rfl | D
  · exact adjustable_zero pm pq
  exact adjustable_iff pm pq (Classical.choice D)

theorem Radius.iff_affordable (r : Radius q R) :
    BalancedOn C R d p ↔ AffordableOn C R d p := by
  rcases r with rfl | D
  · exact balanced_zero pm pq
  exact balanced_iff pm pq (Classical.choice D)

theorem sampled_iff :
    Sampled d low ↔ ∃ C R p, Radius q R ∧ BalancedOn C R d p ∧ low (exceptFor p) := by
  constructor
  · rintro ⟨C,R,p,r,ok,few⟩
    exact ⟨C,R,p,r,(r.iff_balanced pm pq).mp ok,few⟩
  rintro ⟨C,R,p,r,ok,few⟩
  exact ⟨C,R,p,r,(r.iff_balanced pm pq).mpr ok,few⟩

theorem sampled_cost :
    Sampled d low ↔ ∃ C R p, Radius q R ∧ AffordableOn C R d p ∧ low (exceptFor p) := by
  rw [sampled_iff pm pq]
  constructor
  · rintro ⟨C,R,p,r,ok,few⟩
    exact ⟨C,R,p,r,(r.iff_affordable pm pq).mp ok,few⟩
  rintro ⟨C,R,p,r,ok,few⟩
  exact ⟨C,R,p,r,(r.iff_affordable pm pq).mpr ok,few⟩

theorem Sampled.compact (ok : Sampled d low) : Compact d low := by
  obtain ⟨C,R,p,r,yes,few⟩ := ok
  refine ⟨p,?_,few⟩
  rcases r with rfl | D
  · exact (common_iff pm pq).mpr (((adjustable_zero pm pq).mp yes).fixed pm pq)
  exact yes.common pm pq (Classical.choice D)

theorem Sampled.sizes (ok : Sampled d low) : ∃ p, Sizes d p ∧ low (exceptFor p) := by
  obtain ⟨C,R,p,r,yes,few⟩ := ok
  refine ⟨p,sizes_iff.mpr ?_,few⟩
  rcases r with rfl | D
  · exact yes.ancestors_zero
  exact yes.ancestors pm pq (Classical.choice D)

theorem sampled_of_sizes (ok : Sizes d p) (light : Light d p) (few : low (exceptFor p)) :
    Sampled d low :=
  ⟨_,_,p,.inl rfl,((sizes_zero pm pq light).mp ok).adjustable,few⟩

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
