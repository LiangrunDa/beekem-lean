module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyHistory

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
    (tests : Checks S q (flexNear D (zeroRef m q) (.full R) S T))
include tests

theorem flex_history_close (few : UniformSmall (flexLong S T R)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (denied T.d) z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (D.flex_history_miss pm pq hh S T room sparse few)
  let C := zeroRef m q
  exact flex_close pm pq (poly_height pq) (space q) ok ((D.count_poly C pm pq).add (PolyBound.const 1))
    (D.cheap C (.full R) T.d pm pq) (D.deep C (.full R) T.d) T.fast T.before tests

theorem flex_history (few : UniformSmall (flexLong S T R)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (denied T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_history_close pm pq room ok sparse T tests few).iff_small,window_iff]

theorem flex_early (short : early R T.d) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (denied T.d)) :=
  D.flex_history pm pq room ok sparse T tests (flexLong_zero S T short)

end

section

variable (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D (zeroRef m q) (.full R) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D (zeroRef m q) (.full R) S A))
include tests extra

theorem raw_history_close (few : UniformSmall (rawLong S A R)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (denied A.d) z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (enough q)]
  refine close_trans ?_ (D.raw_history_miss pm pq hh S A room sparse few)
  let C := zeroRef m q
  exact raw_close pm pq (poly_height pq) (space q) ok ((D.count_poly C pm pq).add (PolyBound.const 1))
    (D.cheap C (.full R) A.d pm pq) (D.deep C (.full R) A.d) A.fast A.before tests extra

theorem raw_history (few : UniformSmall (rawLong S A R)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (denied A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_history_close pm pq room ok sparse A tests extra few).iff_small,window_iff]

theorem raw_early (short : early R A.d) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (denied A.d)) :=
  D.raw_history pm pq room ok sparse A tests extra (rawLong_zero S A short)

end

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
