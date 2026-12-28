module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileExceptions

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

abbrev flexPriors (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) :=
  Admission.Sampled T.d (fun e ↦ SmallOn bits (flexMass hh S T e))

section
variable (batch : ∀ T : FlexCase P bits m q, flexPriors hh S T)
    (secure : WithRegistration S q reveal (fun T ↦
      flexNear (EditBudget.fixed pq 0) (((batch T).compact pm pq).refs pm pq)
        (.full (fun _ ↦ 1)) S T))
include secure

theorem flex_quantiles_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered_test pm pq room ok (fun T ↦ (batch T).compact pm pq) secure

include ph small in
theorem flex_quantiles :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered pm pq ph room ok small (fun T ↦ (batch T).compact pm pq) secure

end

abbrev rawPriors (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) :=
  Admission.Sampled A.d (fun e ↦ SmallOn bits (rawMass hh S A e))

section
variable (batch : ∀ A : RawCase P bits m q, rawPriors hh S A)
    (secure : WithRegistration S q reveal (fun A ↦
      rawNear (EditBudget.fixed pq 0) (((batch A).compact pm pq).refs pm pq)
        (.full (fun _ ↦ 1)) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq 0) (((batch A).compact pm pq).refs pm pq)
        (.full (fun _ ↦ 1)) S A))
include secure extra

theorem raw_quantiles_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered_test pm pq room ok (fun A ↦ (batch A).compact pm pq) secure extra

include ph small in
theorem raw_quantiles :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered pm pq ph room ok small (fun A ↦ (batch A).compact pm pq) secure extra

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
