module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsRate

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

def RealSub (q : Nat → Nat) (p r : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Replay.RealLog (q z) (Varying.positive q z) k t →
    p z k t → r z k t

def RealIff (q : Nat → Nat) (p r : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Replay.RealLog (q z) (Varying.positive q z) k t →
    (p z k t ↔ r z k t)

def exceptFor (p : PublicEvent m) : PublicEvent m := fun z k t ↦ ¬ p z k t

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) {p r : PublicEvent m}

section
variable (T : FlexCase P bits m q)

noncomputable def flexMass (p : PublicEvent m) (z k : Nat) :=
  Replay.mass (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    (fun _ ↦ p z (clipped q z k)))

theorem flex_mass_zero (all : flexSupports hh S T p) :
    UniformSmall (flexMass hh S T (exceptFor p)) := by
  refine ⟨_,Negligible.zero,fun z k pos ↦ ?_⟩
  let j := clipped q z k
  exact (Replay.event_zero (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (exceptFor p z j)
    (fun b v no ↦ no (all z j (clipped_pos q z pos) (clipped_le q z k) b v))).le

theorem flex_small_of_mass (few : UniformSmall (flexMass hh S T p)) :
    WindowSmall q (flexEvent hh S T p) := by
  rw [← window_iff]
  exact few.mono fun z k _ ↦ Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    (p z (clipped q z k))

end

section
variable (A : RawCase P bits m q)

noncomputable def rawMass (p : PublicEvent m) (z k : Nat) :=
  Replay.mass (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (fun _ ↦ p z (clipped q z k)))

theorem raw_mass_zero (all : rawSupports hh S A p) :
    UniformSmall (rawMass hh S A (exceptFor p)) := by
  refine ⟨_,Negligible.zero,fun z k pos ↦ ?_⟩
  let j := clipped q z k
  exact (Replay.event_zero (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (exceptFor p z j)
    (fun b v no ↦ no (all z j (clipped_pos q z pos) (clipped_le q z k) b v))).le

theorem raw_small_of_mass (few : UniformSmall (rawMass hh S A p)) :
    WindowSmall q (rawEvent hh S A p) := by
  rw [← window_iff]
  exact few.mono fun z k _ ↦ Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (p z (clipped q z k))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
