module

public import Proofs.BeeKEM.Security.SelectLevelsDensityRadius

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

def missed (C : References m q) (R : Nat → Nat) (d : Target.Selectors m q) :
    PublicEvent m := fun z k t ↦ C.pending (.full R) d z k t ∧ ¬overdue d z k t

def Compact (d : Target.Selectors m q) (low : PublicEvent m → Prop) : Prop :=
  ∃ p, Common d p ∧ low (exceptFor p)

theorem overdue_pending : RealSub q (overdue d) (C.pending (.full R) d) := by
  intro z k pos _ t run late
  have no := (denied_overdue d z k pos t run.log).mpr late
  exact ⟨no.1,fun near ↦ no.2 ((run.checked no.1).mp near.full),
    Participation.denied_not_free no⟩

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem from_directory (D : EditBudget q R) (C : References m q) :
    Common d (exceptFor (missed C R d)) := by
  apply (common_between pm pq D).mpr
  refine ⟨C,fun z k pos le t run ↦ ⟨overdue_pending z k pos le t run,?_⟩⟩
  exact fun lost ↦ or_iff_not_imp_left.mpr fun early good ↦ good ⟨lost,early⟩

theorem compact_iff (D : EditBudget q R) {low : PublicEvent m → Prop}
    (mono : ∀ {u v}, RealSub q u v → low v → low u) :
    Compact d low ↔ ∃ C : References m q, low (missed C R d) := by
  constructor
  · rintro ⟨p,yes,few⟩
    obtain ⟨C,between⟩ := (common_between pm pq D).mp yes
    refine ⟨C,mono ?_ few⟩
    exact fun z k pos le t run lost ↦ ((between z k pos le t run).2 lost.1).resolve_left lost.2
  rintro ⟨C,few⟩
  exact ⟨_,from_directory pm pq D C,mono (fun _ _ _ _ _ _ no ↦ not_not.mp no) few⟩

variable {low : PublicEvent m → Prop}

noncomputable def Compact.event (good : Compact d low) : PublicEvent m :=
  Classical.choose good

omit pm pq in
theorem Compact.few (good : Compact d low) : low (exceptFor good.event) :=
  (Classical.choose_spec good).2

omit pm pq in
theorem Compact.common (good : Compact d low) : Common d good.event :=
  (Classical.choose_spec good).1

noncomputable def Compact.refs (good : Compact d low) (pm : PolyBound m) (pq : PolyBound q) :
    References m q :=
  Classical.choose ((common_between pm pq (EditBudget.fixed pq 0)).mp good.common)

theorem Compact.between (good : Compact d low) :
    BetweenEvents q (overdue d) ((good.refs pm pq).pending (.full (fun _ ↦ 1)) d)
      (exceptFor good.event) :=
  Classical.choose_spec ((common_between pm pq (EditBudget.fixed pq 0)).mp good.common)

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
