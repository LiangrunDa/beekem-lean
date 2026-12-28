module

public import Proofs.BeeKEM.Security.SelectLevelsRecentClose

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

def Admissible (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ Screen.Accept k (d z).2.2.1.val t →
    TracePlan.Regular (d z).2.2.1 t ∧ (TracePlan.members (d z).2.2.1 t).card ≤ R z+1 ∧
      ¬ TracePlan.Unseen (d z).2.2.1 t

def GrowingGroup (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ Screen.Accept k (d z).2.2.1.val t →
    TracePlan.SingleEntry t ∧ TracePlan.NoDeletion (d z).2.2.1 t ∧ TracePlan.Visible t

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
    (tests : Checks S q (flexNear D (zeroRef m q) (.full R) S T))
include tests

theorem flex_members :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (memberGap R T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_gap_close pm pq room ok sparse T tests).iff_small,window_iff]

theorem flex_cold (few : UniformSmall (flexIrregular hh S T R)) :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (cold T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_cold_close pm pq room ok sparse T tests few).iff_small,window_iff]

theorem flex_covered (all : flexSupports hh S T (covered R T.d)) :
    UniformSmall (flexKI S hh T.player) := by
  obtain ⟨few,zero⟩ := flex_covered_zero hh S T all
  exact (D.flex_cold pm pq room ok sparse T tests few).mpr zero

theorem flex_admissible (all : flexSupports hh S T (Admissible R T.d)) :
    UniformSmall (flexKI S hh T.player) := by
  apply D.flex_covered pm pq room ok sparse T tests
  intro z k pos le b v hit _
  obtain ⟨⟨once,order⟩,size,seen⟩ := all z k pos le b v hit
  exact ⟨⟨once,order,size⟩,seen⟩

theorem flex_growing (size : ∀ z, m z ≤ R z)
    (all : flexSupports hh S T (GrowingGroup T.d)) :
    UniformSmall (flexKI S hh T.player) := by
  apply D.flex_covered pm pq room ok sparse T tests
  intro z k pos le b v hit
  obtain ⟨once,no,seen⟩ := all z k pos le b v hit
  exact TracePlan.covered_of_additions k _ once no (size z) seen hit

end

section
variable (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D (zeroRef m q) (.full R) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D (zeroRef m q) (.full R) S A))
include tests extra

theorem raw_members :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (memberGap R A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_gap_close pm pq room ok sparse A tests extra).iff_small,window_iff]

theorem raw_cold (few : UniformSmall (rawIrregular hh S A R)) :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (cold A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_cold_close pm pq room ok sparse A tests extra few).iff_small,window_iff]

theorem raw_covered (all : rawSupports hh S A (covered R A.d)) :
    UniformSmall (rawKI S hh A.player q) := by
  obtain ⟨few,zero⟩ := raw_covered_zero hh S A all
  exact (D.raw_cold pm pq room ok sparse A tests extra few).mpr zero

theorem raw_admissible (all : rawSupports hh S A (Admissible R A.d)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply D.raw_covered pm pq room ok sparse A tests extra
  intro z k pos le b v hit _
  obtain ⟨⟨once,order⟩,size,seen⟩ := all z k pos le b v hit
  exact ⟨⟨once,order,size⟩,seen⟩

theorem raw_growing (size : ∀ z, m z ≤ R z)
    (all : rawSupports hh S A (GrowingGroup A.d)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply D.raw_covered pm pq room ok sparse A tests extra
  intro z k pos le b v hit
  obtain ⟨once,no,seen⟩ := all z k pos le b v hit
  exact TracePlan.covered_of_additions k _ once no (size z) seen hit

end

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
