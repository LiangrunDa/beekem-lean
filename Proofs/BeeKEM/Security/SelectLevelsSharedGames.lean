module

public import Proofs.BeeKEM.Security.SelectLevelsSharedLabels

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

open Attention (mass)

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

section
variable (T : FlexCase P bits m q) (p : PublicEvent m) (B : Sharing.Labels m)

noncomputable def flexSharedRisk (z k : Nat) :=
  Replay.jointRisk (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z) (Sharing.conflict T.d p B z k)

def FlexShared :=
  UniformSmall (fun z k ↦ flexSharedRisk hh S T p B z (clipped q z k))

theorem flex_pressure_le (z k : Nat) :
    Sharing.pressure (flexLaw hh S T) T.d p B z k ≤ flexSharedRisk hh S T p B z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_pressure (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z) _

theorem flex_risk_le (C : Sharing.Guide B q) (z k : Nat) :
    flexSharedRisk hh S T p B z k ≤ 4 * (flexLaw hh S T z k).value (Sharing.loss T.d p B C z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_risk_le (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z) _
      (fun _ _ ↦ SharedRows.failure (C z k))

theorem flex_shared_thin (ok : FlexShared hh S T p B) :
    Sharing.Thin (flexLaw hh S T) T.d p B :=
  UniformSmall.mono ok fun z k _ ↦ flex_pressure_le hh S T p B z (clipped q z k)

theorem flex_shared_iff (pm : PolyBound m) (pq : PolyBound q) :
    FlexShared hh S T p B ↔ ∃ C : Sharing.Guide B q, SmallOn bits (flexMass hh S T (Sharing.loss T.d p B C)) := by
  have cmp := flex_compares hh S T
  constructor
  · intro ok
    exact ⟨_,cmp.small.mp ((flex_shared_thin hh S T p B ok).loss_small pm pq)⟩
  rintro ⟨C,ok⟩
  refine ((cmp.small.mpr ok).mul_poly (PolyBound.const 4)).mono fun z k _ ↦ ?_
  rw [Nat.cast_ofNat]
  exact flex_risk_le hh S T p B C z (clipped q z k)

theorem flex_shared_compact_iff (pm : PolyBound m) (pq : PolyBound q) :
    Sharing.Compact (flexLaw hh S T) T.d p ↔ ∃ B : Sharing.Labels m, FlexShared hh S T p B := by
  rw [Sharing.compact_iff pm pq]
  apply exists_congr
  intro I
  rw [Sharing.thin_iff pm pq,flex_shared_iff hh S T p I pm pq]
  exact exists_congr fun _ ↦ (flex_compares hh S T).small

end

section
variable (A : RawCase P bits m q) (p : PublicEvent m) (B : Sharing.Labels m)

noncomputable def rawSharedRisk (z k : Nat) :=
  Replay.jointRisk (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (Sharing.conflict A.d p B z k)

def RawShared :=
  UniformSmall (fun z k ↦ rawSharedRisk hh S A p B z (clipped q z k))

theorem raw_pressure_le (z k : Nat) :
    Sharing.pressure (rawLaw hh S A) A.d p B z k ≤ rawSharedRisk hh S A p B z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_pressure (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) _

theorem raw_risk_le (C : Sharing.Guide B q) (z k : Nat) :
    rawSharedRisk hh S A p B z k ≤ 4 * (rawLaw hh S A z k).value (Sharing.loss A.d p B C z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.joint_risk_le (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) _
      (fun _ _ ↦ SharedRows.failure (C z k))

theorem raw_shared_thin (ok : RawShared hh S A p B) :
    Sharing.Thin (rawLaw hh S A) A.d p B :=
  UniformSmall.mono ok fun z k _ ↦ raw_pressure_le hh S A p B z (clipped q z k)

theorem raw_shared_iff (pm : PolyBound m) (pq : PolyBound q) :
    RawShared hh S A p B ↔ ∃ C : Sharing.Guide B q, SmallOn bits (rawMass hh S A (Sharing.loss A.d p B C)) := by
  have cmp := raw_compares hh S A
  constructor
  · intro ok
    exact ⟨_,cmp.small.mp ((raw_shared_thin hh S A p B ok).loss_small pm pq)⟩
  rintro ⟨C,ok⟩
  refine ((cmp.small.mpr ok).mul_poly (PolyBound.const 4)).mono fun z k _ ↦ ?_
  rw [Nat.cast_ofNat]
  exact raw_risk_le hh S A p B C z (clipped q z k)

theorem raw_shared_compact_iff (pm : PolyBound m) (pq : PolyBound q) :
    Sharing.Compact (rawLaw hh S A) A.d p ↔ ∃ B : Sharing.Labels m, RawShared hh S A p B := by
  rw [Sharing.compact_iff pm pq]
  apply exists_congr
  intro I
  rw [Sharing.thin_iff pm pq,raw_shared_iff hh S A p I pm pq]
  exact exists_congr fun _ ↦ (raw_compares hh S A).small

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
