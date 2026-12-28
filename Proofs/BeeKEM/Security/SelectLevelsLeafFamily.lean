module

public import Proofs.BeeKEM.Security.SelectLevelsLeafRate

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

def fourRef (m q : Nat → Nat) : References m q :=
  ⟨fun _ ↦ 4,PolyBound.const _,fun z _ ↦ LeafChoice.references
    (Varying.positive q z) (LeafChoice.choices (m z) (q z))⟩

def leafGap (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ LeafChoice.missed (Varying.positive q z) k (R z) (d z).2.2.1

theorem leaf_pending (R : Nat → Nat) (d : Target.Selectors m q) :
    (fourRef m q).pending (.full R) d = leafGap R d := by
  funext z k t
  exact propext (LeafChoice.pending_iff (Varying.positive q z))

def leafIrregular (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ LeafChoice.Irregular (Varying.positive q z) k (R z) (d z).2.2.1

def leafCovered (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ LeafChoice.Covered (Varying.positive q z) k (R z) (d z).2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {R : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexLeafIrregular (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z)
    (fun _ ↦ leafIrregular R T.d z j))

theorem flex_leaf_zero (all : flexSupports hh S T (leafCovered R T.d)) :
    UniformSmall (flexLeafIrregular hh S T R) ∧ WindowSmall q (flexEvent hh S T (cold T.d)) := by
  have zero (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) :=
    LeafChoice.covered_zero (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
      (T.d z).2.2.1 (S.S z) (R z) pos (all z k pos le)
  refine ⟨⟨_,Negligible.zero,fun z k pos ↦ ?_⟩,⟨_,Negligible.zero,fun z k pos le ↦ ?_⟩⟩
  · exact (zero z _ (clipped_pos q z pos) (clipped_le q z k)).1.le
  have eq : flexEvent hh S T (cold T.d) z k = 0 := (zero z k pos le).2
  simp [eq]

noncomputable def rawLeafIrregular (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (fun _ ↦ leafIrregular R A.d z j))

theorem raw_leaf_zero (all : rawSupports hh S A (leafCovered R A.d)) :
    UniformSmall (rawLeafIrregular hh S A R) ∧ WindowSmall q (rawEvent hh S A (cold A.d)) := by
  have zero (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) :=
    LeafChoice.covered_zero (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z)
      (A.d z).2.2.1 (S.S z) (R z) pos (all z k pos le)
  refine ⟨⟨_,Negligible.zero,fun z k pos ↦ ?_⟩,⟨_,Negligible.zero,fun z k pos le ↦ ?_⟩⟩
  · exact (zero z _ (clipped_pos q z pos) (clipped_le q z k)).1.le
  have eq : rawEvent hh S A (cold A.d) z k = 0 := (zero z k pos le).2
  simp [eq]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
