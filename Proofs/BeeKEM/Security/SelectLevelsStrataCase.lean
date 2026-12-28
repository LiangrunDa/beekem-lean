module

public import Proofs.BeeKEM.Security.SelectLevelsStrataEvents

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

variable (C : References m q) (r : Threshold R)

theorem flex_near_iff (T : FlexCase P bits m q)
    (tests : Checks S q (flexNear D C r S T)) :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (C.pending r T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_near C r T pm pq room sparse ok tests).iff_small,window_iff]

theorem raw_near_iff (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D C r S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D C r S A)) :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (C.pending r A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_near C r A pm pq room sparse ok tests extra).iff_small,window_iff]

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
