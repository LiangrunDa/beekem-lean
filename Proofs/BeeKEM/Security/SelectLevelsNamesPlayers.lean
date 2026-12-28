module

public import Proofs.BeeKEM.Security.SelectLevelsNamesAgenda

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

open Shapes (Agenda)
open Attention (noEdit)

section
variable (T : FlexCase P bits m q) (C : Agenda m q)

noncomputable def flexShapes (pq : PolyBound q) (S : Setup P bits) (T : FlexCase P bits m q)
    (C : Agenda m q) :=
  flexNear (EditBudget.fixed pq 0) (Shapes.plans T.d C) noEdit S T

variable (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexShapes pq S T C))
include secure

theorem flex_shapes_iff (few : SmallOn bits (flexMass hh S T (exceptFor (Shapes.admits T.d C)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := flex_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (Shapes.plans T.d C) noEdit T (Checks.of_core core ()) (Shapes.between T.d C) few
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]

theorem flex_shapes (few : SmallOn bits (flexMass hh S T (exceptFor (Shapes.admits T.d C)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_shapes_iff pm pq room ok T C secure few).mpr
    (flex_of_on T ((Shapes.overdue_sub T.d C).flex_on pm pq room sparse T few))

theorem flex_regular_shapes (yes : flexSupports hh S T (Shapes.regular T.d C)) :
    UniformSmall (flexKI S hh T.player) := by
  have good : flexSupports hh S T (Shapes.admits T.d C) :=
    fun z k pos le b t ↦ Shapes.of_regular (yes z k pos le b t)
  exact flex_shapes pm pq room ok T C secure (small_on (flex_mass_zero hh S T good))

end

section
variable (A : RawCase P bits m q) (C : Agenda m q)

noncomputable def rawShapes (pq : PolyBound q) (S : Setup P bits) (A : RawCase P bits m q)
    (C : Agenda m q) :=
  rawNear (EditBudget.fixed pq 0) (Shapes.plans A.d C) noEdit S A

noncomputable def shapesRoot (pq : PolyBound q) (S : Setup P bits) (A : RawCase P bits m q)
    (C : Agenda m q) :=
  nearRoot (EditBudget.fixed pq 0) (Shapes.plans A.d C) noEdit S A

variable (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawShapes pq S A C))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (shapesRoot pq S A C))
include secure extra

theorem raw_shapes_iff (few : SmallOn bits (rawMass hh S A (exceptFor (Shapes.admits A.d C)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := raw_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (Shapes.plans A.d C) noEdit A (Checks.of_core core ()) extra (Shapes.between A.d C) few
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]

theorem raw_shapes (few : SmallOn bits (rawMass hh S A (exceptFor (Shapes.admits A.d C)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_shapes_iff pm pq room ok A C secure extra few).mpr
    (raw_of_on A ((Shapes.overdue_sub A.d C).raw_on pm pq room sparse A few))

theorem raw_regular_shapes (yes : rawSupports hh S A (Shapes.regular A.d C)) :
    UniformSmall (rawKI S hh A.player q) := by
  have good : rawSupports hh S A (Shapes.admits A.d C) :=
    fun z k pos le b t ↦ Shapes.of_regular (yes z k pos le b t)
  exact raw_shapes pm pq room ok A C secure extra (small_on (raw_mass_zero hh S A good))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
