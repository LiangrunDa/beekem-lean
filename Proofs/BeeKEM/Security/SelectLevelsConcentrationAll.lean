module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationPlayers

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
variable (seen : ∀ T : FlexCase P bits m q, flexVisible hh S T)
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexPrecision x.1 ((flex_visible_iff hh S x.1 pm pq).mp (seen x.1)) pm pq x.2))
include secure

theorem flex_visible_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_precision_test pm pq room ok (fun T ↦ ((flex_visible_iff hh S T pm pq).mp (seen T))) secure

include ph small in
theorem flex_visible :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_precision pm pq ph room ok small (fun T ↦ ((flex_visible_iff hh S T pm pq).mp (seen T))) secure

end

section
variable (seen : ∀ A : RawCase P bits m q, rawVisible hh S A)
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawPrecision x.1 ((raw_visible_iff hh S x.1 pm pq).mp (seen x.1)) pm pq x.2))
    (extra : ∀ A a, RandomBits.Unary.Root S.S S.T q S.e
      (precisionRoot A ((raw_visible_iff hh S A pm pq).mp (seen A)) pm pq a))
include secure extra

theorem raw_visible_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_precision_test pm pq room ok (fun A ↦ ((raw_visible_iff hh S A pm pq).mp (seen A))) secure extra

include ph small in
theorem raw_visible :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_precision pm pq ph room ok small (fun A ↦ ((raw_visible_iff hh S A pm pq).mp (seen A))) secure extra

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
