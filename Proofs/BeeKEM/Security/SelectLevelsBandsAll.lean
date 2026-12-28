module

public import Proofs.BeeKEM.Security.SelectLevelsBandsIff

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

section
variable
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexGreedy pq hh S x.1 x.2))
include secure

theorem flex_bands_test :
    Target.FlexTest hh S m q ↔ Pinned.FlexAncestors hh S m q ∧ Pinned.FlexBands hh S m q := by
  rw [flex_regional_test pm pq room ok secure]
  exact and_congr_right fun _ ↦ (Pinned.flex_thin_iff pm pq).symm.trans
    (Pinned.flex_thin_bands pm pq)

include ph small in
theorem flex_bands_all :
    FlexAll hh S m q ↔ Pinned.FlexAncestors hh S m q ∧ Pinned.FlexBands hh S m q :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_bands_test pm pq room ok secure)

end

section
variable
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawGreedy pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat),
      RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b))
include secure extra

theorem raw_bands_test :
    Target.RawTest hh S m q ↔ Pinned.RawAncestors hh S m q ∧ Pinned.RawBands hh S m q := by
  rw [raw_regional_test pm pq room ok secure extra]
  exact and_congr_right fun _ ↦ (Pinned.raw_thin_iff pm pq).symm.trans
    (Pinned.raw_thin_bands pm pq)

include ph small in
theorem raw_bands_all :
    RawAll hh S m q ↔ Pinned.RawAncestors hh S m q ∧ Pinned.RawBands hh S m q :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_bands_test pm pq room ok secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
