module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationSmall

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

variable (pm : PolyBound m) (pq : PolyBound q) {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : ActiveSparse S) {p r : PublicEvent m}
include pm pq room sparse

section
variable (T : FlexCase P bits m q)

theorem RealSub.flex_on (sub : RealSub q p r) (few : SmallOn bits (flexMass hh S T r)) :
    SmallOn bits (flexMass hh S T p) := by
  have rare := sparse.repeats pm pq (poly_height pq)
  unfold SmallOn at *
  refine (few.add rare).mono fun z k pos ↦ ?_
  by_cases zero : bits z = 0
  · simp [active,zero]
  let j := clipped q z k
  have bound := Replay.mass_le_of_sub (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (p z j) (r z j)
    (Actor.tagged_limit (fix T.player 0) z) (space q z)
    (sub z j (clipped_pos q z pos) (clipped_le q z k))
  simp only [active,ite_eq_right zero,flexMass]
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room p T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room r T z j]
  exact bound

theorem flex_covered_directory {R : Nat → Nat} (D : EditBudget q R) :
    flexCovered hh S T ↔ ∃ C : References m q,
      SmallOn bits (flexMass hh S T (Admission.missed C R T.d)) :=
  Admission.compact_iff pm pq D fun sub ↦ sub.flex_on pm pq room sparse T

omit pm pq room sparse [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_of_on (few : SmallOn bits (flexMass hh S T p)) :
    WindowSmall q (flexEvent hh S T p) := by
  rw [← window_iff]
  apply UniformSmall.mono few
  intro z k _
  by_cases zero : bits z = 0
  · simp only [magnitude,flexEvent,Replay.diff_empty _ _ _ _ _ _ _ _ zero,abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le
  simp only [active,ite_eq_right zero]
  exact Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    (p z (clipped q z k))

end

section
variable (A : RawCase P bits m q)

theorem RealSub.raw_on (sub : RealSub q p r) (few : SmallOn bits (rawMass hh S A r)) :
    SmallOn bits (rawMass hh S A p) := by
  have rare := sparse.repeats pm pq (poly_height pq)
  unfold SmallOn at *
  refine (few.add rare).mono fun z k pos ↦ ?_
  by_cases zero : bits z = 0
  · simp [active,zero]
  let j := clipped q z k
  have bound := Replay.mass_le_of_sub (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (p z j) (r z j)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z)
    (sub z j (clipped_pos q z pos) (clipped_le q z k))
  simp only [active,ite_eq_right zero,rawMass]
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room p A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room r A z j]
  exact bound

theorem raw_covered_directory {R : Nat → Nat} (D : EditBudget q R) :
    rawCovered hh S A ↔ ∃ C : References m q,
      SmallOn bits (rawMass hh S A (Admission.missed C R A.d)) :=
  Admission.compact_iff pm pq D fun sub ↦ sub.raw_on pm pq room sparse A

omit pm pq room sparse [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_of_on (few : SmallOn bits (rawMass hh S A p)) :
    WindowSmall q (rawEvent hh S A p) := by
  rw [← window_iff]
  apply UniformSmall.mono few
  intro z k _
  by_cases zero : bits z = 0
  · simp only [magnitude,rawEvent,Replay.diff_empty _ _ _ _ _ _ _ _ zero,abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le
  simp only [active,ite_eq_right zero]
  exact Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (p z (clipped q z k))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
