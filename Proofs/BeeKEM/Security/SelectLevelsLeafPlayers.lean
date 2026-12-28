module

public import Proofs.BeeKEM.Security.SelectLevelsLeafClose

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

open LeafChoice (rotatedMembers others exposed)

def Rotating (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Screen.Accept k i.val t → TracePlan.Regular i t ∧ ¬ TracePlan.Unseen i t ∧
      ((exposed t).card + (rotatedMembers i t).card ≤ R z+1 ∨
        2 * (rotatedMembers i t).card + (others i t).card ≤ R z+1)

theorem Rotating.covers {R : Nat → Nat} {d : Target.Selectors m q}
    {z k : Nat} {t : Transcript (User (m z))} (yes : Rotating R d z k t) :
    leafCovered R d z k t := by
  intro hit all
  obtain ⟨reg,visible,le | le⟩ := yes hit
  · exact LeafChoice.covered_of_exposed (Varying.positive q z) reg visible le hit all
  exact LeafChoice.covered_of_rotations (Varying.positive q z) reg visible le hit all

def BoundedRotations (r : Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Screen.Accept k i.val t → TracePlan.SingleEntry t ∧ TracePlan.NoDeletion i t ∧
      TracePlan.Visible t ∧ exposed t ⊆ TracePlan.members i t ∧
      (rotatedMembers i t).card ≤ r+1

theorem BoundedRotations.rotating {r : Nat} {d : Target.Selectors m q}
    {z k : Nat} {t : Transcript (User (m z))} (yes : BoundedRotations r d z k t) :
    Rotating (fun _ ↦ 2*r+1) d z k t := by
  intro hit
  obtain ⟨single,no,vis,sub,size⟩ := yes hit
  refine ⟨⟨single,no.ordered⟩,vis.not_unseen _,.inr ?_⟩
  rw [others,Finset.sdiff_eq_empty_iff_subset.mpr sub,Finset.card_empty]
  simp only [Nat.add_zero]
  omega

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

namespace EditBudget

variable {R : Nat → Nat} (D : EditBudget q R) (pm : PolyBound m) (pq : PolyBound q)
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (sparse : Sparse S)
include pm pq room ok sparse

section
variable (T : FlexCase P bits m q)
    (tests : Checks S q (flexNear D (fourRef m q) (.full R) S T))
include tests

theorem flex_leaf :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (leafGap R T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_leaf_gap_close pm pq room ok sparse T tests).iff_small,window_iff]

theorem flex_leaf_cold (few : UniformSmall (flexLeafIrregular hh S T R)) :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (cold T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_leaf_cold_close pm pq room ok sparse T tests few).iff_small,window_iff]

theorem flex_leaf_covered (all : flexSupports hh S T (leafCovered R T.d)) :
    UniformSmall (flexKI S hh T.player) := by
  obtain ⟨few,zero⟩ := flex_leaf_zero hh S T all
  exact (D.flex_leaf_cold pm pq room ok sparse T tests few).mpr zero

theorem flex_rotating (all : flexSupports hh S T (Rotating R T.d)) :
    UniformSmall (flexKI S hh T.player) := by
  apply D.flex_leaf_covered pm pq room ok sparse T tests
  exact fun z k pos le b v ↦ Rotating.covers (all z k pos le b v)

end

section
variable (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D (fourRef m q) (.full R) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D (fourRef m q) (.full R) S A))
include tests extra

theorem raw_leaf :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (leafGap R A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_leaf_gap_close pm pq room ok sparse A tests extra).iff_small,window_iff]

theorem raw_leaf_cold (few : UniformSmall (rawLeafIrregular hh S A R)) :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (cold A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_leaf_cold_close pm pq room ok sparse A tests extra few).iff_small,window_iff]

theorem raw_leaf_covered (all : rawSupports hh S A (leafCovered R A.d)) :
    UniformSmall (rawKI S hh A.player q) := by
  obtain ⟨few,zero⟩ := raw_leaf_zero hh S A all
  exact (D.raw_leaf_cold pm pq room ok sparse A tests extra few).mpr zero

theorem raw_rotating (all : rawSupports hh S A (Rotating R A.d)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply D.raw_leaf_covered pm pq room ok sparse A tests extra
  exact fun z k pos le b v ↦ Rotating.covers (all z k pos le b v)

end

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
