module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBalance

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

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)

theorem checked {ι : Type*} {F : ι → Paper.Menu P} (pb : PolyBound bits)
    (sec : WithRegistration S q reveal F) : ActiveSparse S ∧ ∀ x, Checks S q (F x) :=
  let h := (withRegistration_iff pb).mp sec
  ⟨h.2,Checks.of_core h.1⟩

include room ok

section
variable (T : FlexCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flex pm pq pl (Spot.always m q) S T))
include secure

theorem flex_iff :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (rest T.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  rw [Phase.Private.flex_eq,
    (flex_close pm pq pl room ok T sparse (tests ())).iff_small,window_iff]

theorem flex_supported {p : PublicEvent m} (sub : RealSub q p (safe T.d L))
    (all : flexSupports hh S T p) : UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  have bad : RealSub q (rest T.d L) (exceptFor p) :=
    fun z k pos le t run no yes ↦ no.2 (sub z k pos le t run yes no.1)
  exact (flex_iff pm pq pl room ok T secure).mpr (flex_of_on T
    (bad.flex_on pm pq room sparse T (small_on (flex_mass_zero hh S T all))))

end

section
variable (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ raw pm pq pl (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (root pm pq pl (Spot.always m q) S A))
include secure out

theorem raw_iff :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (rest A.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  rw [Phase.Private.raw_eq,
    (raw_close pm pq pl room ok A sparse (tests ()) out).iff_small,window_iff]

theorem raw_supported {p : PublicEvent m} (sub : RealSub q p (safe A.d L))
    (all : rawSupports hh S A p) : UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  have bad : RealSub q (rest A.d L) (exceptFor p) :=
    fun z k pos le t run no yes ↦ no.2 (sub z k pos le t run yes no.1)
  exact (raw_iff pm pq pl room ok A secure out).mpr (raw_of_on A
    (bad.raw_on pm pq room sparse A (small_on (raw_mass_zero hh S A all))))

end

section
variable (secure : WithRegistration S q reveal (flex pm pq pl (Spot.always m q) S))
include secure

theorem flex_test : Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (rest T.d L)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  exact flex_test_close (fun T ↦ flexEvent hh S T (rest T.d L))
    fun T ↦ flex_close pm pq pl room ok T sparse (tests T)

include ph small in
theorem flex_all : FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (rest T.d L)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans (flex_test pm pq pl room ok secure)

end

section
variable (secure : WithRegistration S q reveal (raw pm pq pl (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (root pm pq pl (Spot.always m q) S A))
include secure out

theorem raw_test : Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (rest A.d L)) := by
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  exact raw_test_close (fun A ↦ rawEvent hh S A (rest A.d L))
    fun A ↦ raw_close pm pq pl room ok A sparse (tests A) (out A)

include ph small in
theorem raw_all : RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (rest A.d L)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans (raw_test pm pq pl room ok secure out)

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
