module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesEvents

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

variable {R : Nat → Nat}

section
variable (T : FlexCase P bits m q) (D : EditBudget q R)

noncomputable def flexVolumes (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (T : FlexCase P bits m q) (D : EditBudget q R) (H J : IntervalBudget) :=
  flexNear D (VolumeBooks.refs pm pq H (VolumeBooks.scale pm pq H J)) (.full R) S T

theorem flex_volume_iff (H J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexVolumes pm pq S T D H J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (VolumeBooks.paid R T.d H J)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered_iff pm pq room ok D (VolumeBooks.refs pm pq H (VolumeBooks.scale pm pq H J))
    (.full R) T secure (VolumeBooks.between pm pq H J R T.d) few

theorem flex_volumes (H J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexVolumes pm pq S T D H J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (VolumeBooks.safe R T.d H J)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_volume_iff pm pq room ok T D H J secure
    ((VolumeBooks.paid_sub H J R T.d).flex_on pm pq room sparse T few)).mpr
    (flex_of_on T ((VolumeBooks.late_sub H J R T.d).flex_on pm pq room sparse T few))

theorem flex_interval_crop (H J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexVolumes pm pq S T D H (VolumeBooks.adapt pq J)))
    (few : SmallOn bits (flexMass hh S T (exceptFor (VolumeBooks.clippedCells R T.d H J)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_volumes pm pq room ok T D H (VolumeBooks.adapt pq J) secure
    ((VolumeBooks.crop_sub pq H J R T.d).flex_on pm pq room sparse T few)

theorem flex_pair_cost (r : Nat) (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexVolumes pm pq S T D (VolumeBooks.band pq r) (VolumeBooks.adapt pq J)))
    (few : SmallOn bits (flexMass hh S T (exceptFor (VolumeBooks.paired R T.d r J)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_interval_crop pm pq room ok T D (VolumeBooks.band pq r) J secure
    ((VolumeBooks.pair_sub pq J R T.d r).flex_on pm pq room sparse T few)

theorem flex_frequent_orbit
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexVolumes pm pq S T D (VolumeBooks.band pq 0) (VolumeBooks.adapt pq (VolumeBooks.twice D))))
    (yes : flexSupports hh S T (VolumeBooks.frequent R T.d)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_pair_cost pm pq room ok T D 0 (VolumeBooks.twice D) secure
    ((VolumeBooks.frequent_sub D T.d).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

end

section
variable (A : RawCase P bits m q) (D : EditBudget q R)

noncomputable def rawVolumes (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (D : EditBudget q R) (H J : IntervalBudget) :=
  rawNear D (VolumeBooks.refs pm pq H (VolumeBooks.scale pm pq H J)) (.full R) S A

noncomputable def volumeRoot (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (D : EditBudget q R) (H J : IntervalBudget) :=
  nearRoot D (VolumeBooks.refs pm pq H (VolumeBooks.scale pm pq H J)) (.full R) S A

theorem raw_volume_iff (H J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawVolumes pm pq S A D H J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (volumeRoot pm pq S A D H J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (VolumeBooks.paid R A.d H J)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered_iff pm pq room ok D (VolumeBooks.refs pm pq H (VolumeBooks.scale pm pq H J))
    (.full R) A secure extra (VolumeBooks.between pm pq H J R A.d) few

theorem raw_volumes (H J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawVolumes pm pq S A D H J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (volumeRoot pm pq S A D H J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (VolumeBooks.safe R A.d H J)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_volume_iff pm pq room ok A D H J secure extra
    ((VolumeBooks.paid_sub H J R A.d).raw_on pm pq room sparse A few)).mpr
    (raw_of_on A ((VolumeBooks.late_sub H J R A.d).raw_on pm pq room sparse A few))

theorem raw_interval_crop (H J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawVolumes pm pq S A D H (VolumeBooks.adapt pq J)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (volumeRoot pm pq S A D H (VolumeBooks.adapt pq J)))
    (few : SmallOn bits (rawMass hh S A (exceptFor (VolumeBooks.clippedCells R A.d H J)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_volumes pm pq room ok A D H (VolumeBooks.adapt pq J) secure extra
    ((VolumeBooks.crop_sub pq H J R A.d).raw_on pm pq room sparse A few)

theorem raw_pair_cost (r : Nat) (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawVolumes pm pq S A D (VolumeBooks.band pq r) (VolumeBooks.adapt pq J)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (volumeRoot pm pq S A D (VolumeBooks.band pq r) (VolumeBooks.adapt pq J)))
    (few : SmallOn bits (rawMass hh S A (exceptFor (VolumeBooks.paired R A.d r J)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_interval_crop pm pq room ok A D (VolumeBooks.band pq r) J secure extra
    ((VolumeBooks.pair_sub pq J R A.d r).raw_on pm pq room sparse A few)

theorem raw_frequent_orbit
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawVolumes pm pq S A D (VolumeBooks.band pq 0) (VolumeBooks.adapt pq (VolumeBooks.twice D))))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (volumeRoot pm pq S A D (VolumeBooks.band pq 0) (VolumeBooks.adapt pq (VolumeBooks.twice D))))
    (yes : rawSupports hh S A (VolumeBooks.frequent R A.d)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_pair_cost pm pq room ok A D 0 (VolumeBooks.twice D) secure extra
    ((VolumeBooks.frequent_sub D A.d).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
