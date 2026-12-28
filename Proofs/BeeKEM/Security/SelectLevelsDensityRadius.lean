module

public import Proofs.BeeKEM.Security.SelectLevelsDensityShared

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

def Common (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ B : Nat → Nat, PolyBound B ∧ (∀ z, 0 < B z) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      Density.Shared (Varying.positive q z) k (B z) (d z).2.2.1 (p z k)

def Fixed (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ C : References m q, ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∀ t, Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t →
      ∃ a, (Evidence.byLog (q z) (height q z) k t).Valid (Replay.Mixed.encode (d z).2.2.1
        (C.table z k a))

theorem fixed_iff : Fixed d p ↔ Listed (fun _ ↦ 0) d p := by
  constructor
  · rintro ⟨C,yes⟩
    refine ⟨C,fun z k pos le t need ↦ (RowBox.near_iff _).mpr ?_⟩
    obtain ⟨a,good⟩ := yes z k pos le t need
    exact ⟨a,(Density.serves_zero need.2.1).mpr good⟩
  rintro ⟨C,yes⟩
  refine ⟨C,fun z k pos le t need ↦ ?_⟩
  obtain ⟨a,good⟩ := (RowBox.near_iff _).mp (yes z k pos le t need)
  exact ⟨a,(Density.serves_zero need.2.1).mp good⟩

theorem zero_iff : Common d p ↔ Batched (fun _ ↦ 0) d p := by
  simp only [Common,Batched,Density.shared_iff]

theorem Listed.mono {L : Nat → Nat} (ok : Listed L d p) (le : ∀ z, L z ≤ R z) : Listed R d p := by
  obtain ⟨C,all⟩ := ok
  exact ⟨C,fun z k pos cap t need ↦ (all z k pos cap t need).mono (le z)⟩

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

noncomputable def unfoldRefs (pm : PolyBound m) (pq : PolyBound q) (D : EditBudget q R)
    (C : References m q) : References m q :=
  ⟨D.count C,D.count_poly C pm pq,fun z k ↦ (D.book C z k).trial⟩

theorem listed_zero (D : EditBudget q R) : Listed R d p ↔ Listed (fun _ ↦ 0) d p := by
  refine ⟨?_,fun zero ↦ zero.mono fun _ ↦ Nat.zero_le _⟩
  rintro ⟨C,all⟩
  exact ⟨unfoldRefs pm pq D C,fun z k pos le t need ↦
    Density.expand need.2.1 (D.rich_at C (.full R) z k) need.2.2.1 (all z k pos le t need)⟩

theorem common_iff : Common d p ↔ Fixed d p :=
  zero_iff.trans ((batched_iff pm pq).trans fixed_iff.symm)

theorem paid_iff (D : EditBudget q R) : Common d p ↔ Listed R d p :=
  (common_iff pm pq).trans (fixed_iff.trans (listed_zero pm pq D).symm)

theorem prior_iff (D : EditBudget q R) : Common d p ↔ Distributed R d p :=
  (paid_iff pm pq D).trans (distributed_iff pm pq).symm

theorem common_between (D : EditBudget q R) : Common d p ↔ ∃ C : References m q,
    BetweenEvents q (overdue d) (C.pending (.full R) d) (exceptFor p) := by
  rw [paid_iff pm pq D,Listed]
  exact exists_congr fun _ ↦ all_iff

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
