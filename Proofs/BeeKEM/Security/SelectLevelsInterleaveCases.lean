module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveSplit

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

section
variable (T : FlexCase P bits m q)

noncomputable def flexPanelRate (p : PublicEvent m) : Panels.Rates :=
  fun z k ↦ Replay.jointFit (q := q z) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (S.S z) (height q z) (T.d z).2.2.1 (p z k)

theorem flex_calibrated {p : PublicEvent m} (ok : Panels.Legal T.d p) :
    Panels.Calibrated (flexLaw hh S T) T.d p (flexPanelRate hh S T p) := by
  intro z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_calibrated (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z) _ _ _ (ok z k)

theorem flex_panels_iff :
    Panels.Flexible q (flexPanelRate hh S T (Attention.eligible T.d)) ↔
      Attention.Detectable (flexLaw hh S T) T.d :=
  Panels.calibrated_iff (flex_calibrated hh S T (Panels.eligible_legal _))

theorem flex_panels_split :
    Panels.Flexible q (flexPanelRate hh S T (Panels.screened T.d)) ↔
      Panels.Flexible q (flexPanelRate hh S T (Attention.eligible T.d)) ∧
        SmallOn bits (flexMass hh S T (Panels.late T.d)) := by
  rw [Panels.split_iff (flex_calibrated hh S T (Panels.screened_legal _)),
    flex_panels_iff,(flex_compares hh S T).small]

end

section
variable (A : RawCase P bits m q)

noncomputable def rawPanelRate (p : PublicEvent m) : Panels.Rates :=
  fun z k ↦ Replay.jointFit (q := q z) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (height q z) (A.d z).2.2.1 (p z k)

theorem raw_calibrated {p : PublicEvent m} (ok : Panels.Legal A.d p) :
    Panels.Calibrated (rawLaw hh S A) A.d p (rawPanelRate hh S A p) := by
  intro z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_calibrated (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) _ _ _ (ok z k)

theorem raw_panels_iff :
    Panels.Flexible q (rawPanelRate hh S A (Attention.eligible A.d)) ↔
      Attention.Detectable (rawLaw hh S A) A.d :=
  Panels.calibrated_iff (raw_calibrated hh S A (Panels.eligible_legal _))

theorem raw_panels_split :
    Panels.Flexible q (rawPanelRate hh S A (Panels.screened A.d)) ↔
      Panels.Flexible q (rawPanelRate hh S A (Attention.eligible A.d)) ∧
        SmallOn bits (rawMass hh S A (Panels.late A.d)) := by
  rw [Panels.split_iff (raw_calibrated hh S A (Panels.screened_legal _)),
    raw_panels_iff,(raw_compares hh S A).small]

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
