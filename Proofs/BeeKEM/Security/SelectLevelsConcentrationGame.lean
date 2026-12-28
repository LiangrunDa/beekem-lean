module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationApprox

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

open Attention (Law Visible Compares)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

section
variable (T : FlexCase P bits m q)

noncomputable def flexLaw : Law m := by
  intro z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.jointWeight (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)

theorem flex_compares : Compares q bits (flexLaw hh S T) (flexMass hh S T) := by
  intro p z k
  let j := clipped q z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_compare (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (p z j)

abbrev flexVisible := Visible bits T.d (flexMass hh S T)

theorem flex_visible_iff (pm : PolyBound m) (pq : PolyBound q) :
    flexVisible hh S T ↔ flexApprox hh S T :=
  ((flex_compares hh S T).iff_visible pm pq).symm

theorem flex_local_iff (pm : PolyBound m) (pq : PolyBound q) :
    Attention.Local (flexLaw hh S T) T.d ↔ flexApprox hh S T :=
  Attention.detectable_iff_local.symm.trans ((flex_compares hh S T).iff_approximate pm pq)

end

section
variable (A : RawCase P bits m q)

noncomputable def rawLaw : Law m := by
  intro z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.jointWeight (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)

theorem raw_compares : Compares q bits (rawLaw hh S A) (rawMass hh S A) := by
  intro p z k
  let j := clipped q z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_compare (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (p z j)

abbrev rawVisible := Visible bits A.d (rawMass hh S A)

theorem raw_visible_iff (pm : PolyBound m) (pq : PolyBound q) :
    rawVisible hh S A ↔ rawApprox hh S A :=
  ((raw_compares hh S A).iff_visible pm pq).symm

theorem raw_local_iff (pm : PolyBound m) (pq : PolyBound q) :
    Attention.Local (rawLaw hh S A) A.d ↔ rawApprox hh S A :=
  Attention.detectable_iff_local.symm.trans ((raw_compares hh S A).iff_approximate pm pq)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
