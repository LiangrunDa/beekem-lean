module

public import Proofs.BeeKEM.Security.SelectLevelsMixedClose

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
variable {pick : FlexCase P bits m q → MixedBudget}
    (secure : Paper.Menu.Core S q reveal (fun T ↦ flexReplay ((pick T).menu pm pq) S T))
include secure

theorem flex_mixed_test (few : ∀ T, UniformSmall ((pick T).flexOver S T)) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (denied T.d)) fun T ↦
    (pick T).flex_close_to_denied pm pq T room sparse ok (few T) (Checks.of_core secure T)

include ph small

theorem flex_mixed (few : ∀ T, UniformSmall ((pick T).flexOver S T)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_mixed_test pm pq room ok sparse secure few)

end

section
variable {pick : RawCase P bits m q → MixedBudget}
    (secure : Paper.Menu.Core S q reveal (fun A ↦ rawReplay ((pick A).menu pm pq) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (replayRoot ((pick A).menu pm pq) S A))
include secure extra

theorem raw_mixed_test (few : ∀ A, UniformSmall ((pick A).rawOver S A)) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (denied A.d)) fun A ↦
    (pick A).raw_close_to_denied pm pq A room sparse ok (few A) (Checks.of_core secure A) (extra A)

include ph small

theorem raw_mixed (few : ∀ A, UniformSmall ((pick A).rawOver S A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_mixed_test pm pq room ok sparse secure extra few)

end

variable (cost : PolyBound (combinations q))
include ph small cost

theorem flex_optimal
    (secure : Paper.Menu.Core S q reveal (fun T ↦
      flexReplay ((MixedBudget.full cost).menu pm pq) S T)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (denied T.d)) :=
  flex_mixed (pick := fun _ ↦ MixedBudget.full cost) pm pq ph room ok small sparse secure
    (fun T ↦ MixedBudget.flexOver_zero S T cost)

theorem raw_optimal
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawReplay ((MixedBudget.full cost).menu pm pq) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (replayRoot ((MixedBudget.full cost).menu pm pq) S A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (denied A.d)) :=
  raw_mixed (pick := fun _ ↦ MixedBudget.full cost) pm pq ph room ok small sparse secure extra
    (fun A ↦ MixedBudget.rawOver_zero S A cost)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
