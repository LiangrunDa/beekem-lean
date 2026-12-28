module

public import Proofs.BeeKEM.Security.SelectLevelsConeSchedule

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

open History (Schedule plans follows compliant)
open Attention (noEdit)

section
variable (T : FlexCase P bits m q) (C : Schedule m)

noncomputable def flexSchedule (pq : PolyBound q) (S : Setup P bits) (T : FlexCase P bits m q)
    (C : Schedule m) :=
  flexNear (EditBudget.fixed pq 0) (History.plans T.d C) noEdit S T

variable (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexSchedule pq S T C))
include secure

theorem flex_schedule_iff (few : SmallOn bits (flexMass hh S T (exceptFor (follows T.d C)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := flex_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (History.plans T.d C) noEdit T (Checks.of_core core ()) (History.plans_between T.d C) few
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]

theorem flex_schedule (yes : flexSupports hh S T (compliant T.d C)) :
    UniformSmall (flexKI S hh T.player) := by
  have follow : flexSupports hh S T (follows T.d C) :=
    fun z k pos le b t ↦ (yes z k pos le b t).2
  have safe : flexSupports hh S T (reviewed T.d) :=
    fun z k pos le b t ↦ (yes z k pos le b t).1
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_schedule_iff pm pq room ok T C secure
    (small_on (flex_mass_zero hh S T follow))).mpr
      (flex_of_on T ((reviewed_sub T.d).flex_on pm pq room sparse T
        (small_on (flex_mass_zero hh S T safe))))

end

section
variable (A : RawCase P bits m q) (C : Schedule m)

noncomputable def rawSchedule (pq : PolyBound q) (S : Setup P bits) (A : RawCase P bits m q)
    (C : Schedule m) :=
  rawNear (EditBudget.fixed pq 0) (History.plans A.d C) noEdit S A

noncomputable def scheduleRoot (pq : PolyBound q) (S : Setup P bits) (A : RawCase P bits m q)
    (C : Schedule m) :=
  nearRoot (EditBudget.fixed pq 0) (History.plans A.d C) noEdit S A

variable (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawSchedule pq S A C))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (scheduleRoot pq S A C))
include secure extra

theorem raw_schedule_iff (few : SmallOn bits (rawMass hh S A (exceptFor (follows A.d C)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := raw_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (History.plans A.d C) noEdit A (Checks.of_core core ()) extra (History.plans_between A.d C) few
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]

theorem raw_schedule (yes : rawSupports hh S A (compliant A.d C)) :
    UniformSmall (rawKI S hh A.player q) := by
  have follow : rawSupports hh S A (follows A.d C) :=
    fun z k pos le b t ↦ (yes z k pos le b t).2
  have safe : rawSupports hh S A (reviewed A.d) :=
    fun z k pos le b t ↦ (yes z k pos le b t).1
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_schedule_iff pm pq room ok A C secure extra
    (small_on (raw_mass_zero hh S A follow))).mpr
      (raw_of_on A ((reviewed_sub A.d).raw_on pm pq room sparse A
        (small_on (raw_mass_zero hh S A safe))))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
