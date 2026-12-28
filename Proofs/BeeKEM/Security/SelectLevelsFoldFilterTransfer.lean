module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterCombine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace RosterCases

open Varying (height poly_height)
open Registration
open RosterTest
open TracePlan (InitialClear Unseen extra)
open Folded.Threshold (overdue_iff)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S)
include pm pq room sparse

section
variable (T : FlexCase P bits m q)

theorem flex_transfers : Transfers q (flexScore hh S T) := by
  intro p r same
  change WindowSmall q (flexEvent hh S T p) ↔ WindowSmall q (flexEvent hh S T r)
  have close := same.flex_active (hh := hh) pm pq room sparse T
  rw [← window_iff,← window_iff,close.iff_small]

theorem flex_four (secure : Target.FlexTest hh S m q) :
    four T.d (flexScore hh S T) := by
  have move : Transfers q (flexScore hh S T) := flex_transfers (hh := hh) pm pq room sparse T
  apply separate _ _ move
  intro a
  have same := test_iff T.d pm pq a
  apply (move same).mp
  obtain ⟨ε,small,le⟩ := FinalTests.flex_all_windows pq secure T
    (Pinned.cell T.d (groups m pq) (FinalTests.overdueTest pm pq T.d) (fun _ ↦ a))
  exact ⟨ε,small,fun z k pos _ ↦ le z k pos⟩

theorem flex_initial (yes : three T.d (flexScore hh S T)) :
    WindowSmall q (flexEvent hh S T (initialHit T.d)) :=
  three_initial _ _ (flex_transfers pm pq room sparse T) (flex_additive hh S T) yes

theorem flex_overdue (yes : four T.d (flexScore hh S T)) :
    WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  four_overdue _ _ (flex_transfers pm pq room sparse T) (flex_additive hh S T) yes

end

section
variable (A : RawCase P bits m q)

theorem raw_transfers : Transfers q (rawScore hh S A) := by
  intro p r same
  change WindowSmall q (rawEvent hh S A p) ↔ WindowSmall q (rawEvent hh S A r)
  have close := same.raw_active (hh := hh) pm pq room sparse A
  rw [← window_iff,← window_iff,close.iff_small]

theorem raw_four (secure : Target.RawTest hh S m q) :
    four A.d (rawScore hh S A) := by
  have move : Transfers q (rawScore hh S A) := raw_transfers (hh := hh) pm pq room sparse A
  apply separate _ _ move
  intro a
  have same := test_iff A.d pm pq a
  apply (move same).mp
  obtain ⟨ε,small,le⟩ := FinalTests.raw_all_windows pq secure A
    (Pinned.cell A.d (groups m pq) (FinalTests.overdueTest pm pq A.d) (fun _ ↦ a))
  exact ⟨ε,small,fun z k pos _ ↦ le z k pos⟩

theorem raw_initial (yes : three A.d (rawScore hh S A)) :
    WindowSmall q (rawEvent hh S A (initialHit A.d)) :=
  three_initial _ _ (raw_transfers pm pq room sparse A) (raw_additive hh S A) yes

theorem raw_overdue (yes : four A.d (rawScore hh S A)) :
    WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  four_overdue _ _ (raw_transfers pm pq room sparse A) (raw_additive hh S A) yes

end

end RosterCases

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
