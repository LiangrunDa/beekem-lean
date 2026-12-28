module

public import Proofs.BeeKEM.Security.SelectLevelsDensityExceptions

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

def reviewed (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Screen.Accept k i.val t → TracePlan.CheckedOld (Varying.positive q z) k i t ∨
      (TracePlan.Regular i t ∧ ¬TracePlan.Unseen i t)

theorem reviewed_sub (d : Target.Selectors m q) :
    RealSub q (overdue d) (exceptFor (reviewed d)) := by
  intro z k pos _ t run late good
  have no := (denied_overdue d z k pos t run.log).mpr late
  obtain yes | ⟨reg,vis⟩ := good no.1
  · exact no.2 yes
  exact no.2 ((run.checked no.1).mp ((run.full no.1 reg pos).mpr vis))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

abbrev flexCompact (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) :=
  Admission.Compact T.d (fun e ↦ UniformSmall (flexMass hh S T e))

theorem flex_compact_of_support (T : FlexCase P bits m q) (yes : Admission.Common T.d p)
    (all : flexSupports hh S T p) : flexCompact hh S T :=
  ⟨p,yes,flex_mass_zero hh S T all⟩

abbrev rawCompact (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) :=
  Admission.Compact A.d (fun e ↦ UniformSmall (rawMass hh S A e))

theorem raw_compact_of_support (A : RawCase P bits m q) (yes : Admission.Common A.d p)
    (all : rawSupports hh S A p) : rawCompact hh S A :=
  ⟨p,yes,raw_mass_zero hh S A all⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (sparse : Sparse S) {R : Nat → Nat} (D : EditBudget q R)
include pm pq room sparse D

theorem flex_compact_iff (T : FlexCase P bits m q) :
    flexCompact hh S T ↔ ∃ C : References m q,
      UniformSmall (flexMass hh S T (Admission.missed C R T.d)) :=
  Admission.compact_iff pm pq D fun sub ↦ sub.flex_mass pm pq room sparse T

theorem raw_compact_iff (A : RawCase P bits m q) :
    rawCompact hh S A ↔ ∃ C : References m q,
      UniformSmall (rawMass hh S A (Admission.missed C R A.d)) :=
  Admission.compact_iff pm pq D fun sub ↦ sub.raw_mass pm pq room sparse A

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
