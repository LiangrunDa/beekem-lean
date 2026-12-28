module

public import Proofs.BeeKEM.Security.SelectLevelsDensityMass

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

    (sparse : Sparse S)

include pm pq room ok sparse

section
variable (T : FlexCase P bits m q) (choice : flexCompact hh S T)
    (tests : Checks S q
      (flexNear (EditBudget.fixed pq 0) (choice.refs pm pq) (.full (fun _ ↦ 1)) S T))
include tests

theorem flex_partial_close :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) :=
  close_trans ((EditBudget.fixed pq 0).flex_near (choice.refs pm pq) (.full (fun _ ↦ 1))
    T pm pq room sparse ok tests)
    ((choice.between pm pq).flex_close pm pq room sparse T choice.few)

theorem flex_partial_iff :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (flex_partial_close pm pq room ok sparse T choice tests).iff_small,window_iff]

theorem flex_partial_checked (all : flexSupports hh S T (reviewed T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  (flex_partial_iff pm pq room ok sparse T choice tests).mpr
    ((reviewed_sub T.d).flex_small pm pq room sparse T all)

end

section
variable (A : RawCase P bits m q) (choice : rawCompact hh S A)
    (tests : Checks S q
      (rawNear (EditBudget.fixed pq 0) (choice.refs pm pq) (.full (fun _ ↦ 1)) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq 0) (choice.refs pm pq) (.full (fun _ ↦ 1)) S A))
include tests extra

theorem raw_partial_close :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) :=
  close_trans ((EditBudget.fixed pq 0).raw_near (choice.refs pm pq) (.full (fun _ ↦ 1))
    A pm pq room sparse ok tests extra)
    ((choice.between pm pq).raw_close pm pq room sparse A choice.few)

theorem raw_partial_iff :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (raw_partial_close pm pq room ok sparse A choice tests extra).iff_small,window_iff]

theorem raw_partial_checked (all : rawSupports hh S A (reviewed A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  (raw_partial_iff pm pq room ok sparse A choice tests extra).mpr
    ((reviewed_sub A.d).raw_small pm pq room sparse A all)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
