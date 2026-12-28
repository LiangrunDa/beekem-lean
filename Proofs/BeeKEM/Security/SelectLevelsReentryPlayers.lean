module

public import Proofs.BeeKEM.Security.SelectLevelsReentryEvents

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

theorem flex_roster_close :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (rosterGap R T.d) z (clipped q z k)) :=
  close_trans (D.flex_leaf_gap_close pm pq room ok sparse T tests)
    ((roster_iff R T.d).flex_close pm pq room sparse T)

theorem flex_initial_hit_close (few : UniformSmall (flexMass hh S T (afterInitial R T.d))) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (initialHit T.d) z (clipped q z k)) :=
  close_trans (D.flex_leaf_gap_close pm pq room ok sparse T tests)
    ((initial_between R T.d).flex_close pm pq room sparse T few)

theorem flex_roster_paid (all : flexSupports hh S T (rosterPaid R T.d)) :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (initialHit T.d)) := by
  have few := (after_sub R T.d).flex_mass pm pq room sparse T (flex_mass_zero hh S T all)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_initial_hit_close pm pq room ok sparse T tests few).iff_small,window_iff]

theorem flex_roster_covered (all : flexSupports hh S T (rosterCovered R T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  (D.flex_leaf pm pq room ok sparse T tests).mpr
    ((roster_sub R T.d).flex_small pm pq room sparse T all)

end

section
variable (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D (fourRef m q) (.full R) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D (fourRef m q) (.full R) S A))
include tests extra

theorem raw_roster_close :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (rosterGap R A.d) z (clipped q z k)) :=
  close_trans (D.raw_leaf_gap_close pm pq room ok sparse A tests extra)
    ((roster_iff R A.d).raw_close pm pq room sparse A)

theorem raw_initial_hit_close (few : UniformSmall (rawMass hh S A (afterInitial R A.d))) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (initialHit A.d) z (clipped q z k)) :=
  close_trans (D.raw_leaf_gap_close pm pq room ok sparse A tests extra)
    ((initial_between R A.d).raw_close pm pq room sparse A few)

theorem raw_roster_paid (all : rawSupports hh S A (rosterPaid R A.d)) :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (initialHit A.d)) := by
  have few := (after_sub R A.d).raw_mass pm pq room sparse A (raw_mass_zero hh S A all)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_initial_hit_close pm pq room ok sparse A tests extra few).iff_small,window_iff]

theorem raw_roster_covered (all : rawSupports hh S A (rosterCovered R A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  (D.raw_leaf pm pq room ok sparse A tests extra).mpr
    ((roster_sub R A.d).raw_small pm pq room sparse A all)

end

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
