module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityFamily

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

namespace Budgeted

variable {R : Nat → Nat} (D : Budgeted q R) (pm : PolyBound m) (pq : PolyBound q)
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (sparse : Sparse S)
include pm pq room ok sparse

section

variable (T : FlexCase P bits m q)
    (tests : Checks S q (flexRanked (D.guide m) S T))
include tests

theorem flex_capacity_close (few : UniformSmall (flexCrowded S T R)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (denied T.d) z (clipped q z k)) := by
  rw [flex_total_height hh (Varying.positive q) S room (Family.enough q)]
  refine close_trans ?_ (D.flex_capacity_miss pm pq hh S T room sparse few)
  let C := D.guide m
  exact flex_close pm pq (poly_height pq) (space q) ok ((C.count_poly pm pq).add (PolyBound.const 1))
    (C.cheap T.d pm pq) (C.deep T.d) T.fast T.before tests

theorem flex_capacity (few : UniformSmall (flexCrowded S T R)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (denied T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,
    (D.flex_capacity_close pm pq room ok sparse T tests few).iff_small,window_iff]

theorem flex_within (short : withinRadius R T.d) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (denied T.d)) :=
  D.flex_capacity pm pq room ok sparse T tests (flexCrowded_zero S T short)

end

section

variable (A : RawCase P bits m q)
    (tests : Checks S q (rawRanked (D.guide m) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (rankedRoot (D.guide m) S A))
include tests extra

theorem raw_capacity_close (few : UniformSmall (rawCrowded S A R)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (denied A.d) z (clipped q z k)) := by
  rw [raw_total_height hh (Varying.positive q) S room (Family.enough q)]
  refine close_trans ?_ (D.raw_capacity_miss pm pq hh S A room sparse few)
  let C := D.guide m
  exact raw_close pm pq (poly_height pq) (space q) ok ((C.count_poly pm pq).add (PolyBound.const 1))
    (C.cheap A.d pm pq) (C.deep A.d) A.fast A.before tests extra

theorem raw_capacity (few : UniformSmall (rawCrowded S A R)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (denied A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,
    (D.raw_capacity_close pm pq room ok sparse A tests extra few).iff_small,window_iff]

theorem raw_within (short : withinRadius R A.d) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (denied A.d)) :=
  D.raw_capacity pm pq room ok sparse A tests extra (rawCrowded_zero S A short)

end

end Budgeted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
