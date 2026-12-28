module

public import Proofs.BeeKEM.Security.SelectLevelsDensityPlayers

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
variable (batch : ∀ T : FlexCase P bits m q, flexCompact hh S T)
    (secure : Paper.Menu.Core S q reveal (fun T ↦
      flexNear (EditBudget.fixed pq 0) ((batch T).refs pm pq) (.full (fun _ ↦ 1)) S T))
include secure

theorem flex_partial_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦
    flex_partial_close pm pq room ok sparse T (batch T) (Checks.of_core secure T)

include ph small in
theorem flex_partial :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_partial_test pm pq room ok sparse batch secure)

end

section
variable (batch : ∀ A : RawCase P bits m q, rawCompact hh S A)
    (secure : Paper.Menu.Core S q reveal (fun A ↦
      rawNear (EditBudget.fixed pq 0) ((batch A).refs pm pq) (.full (fun _ ↦ 1)) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq 0) ((batch A).refs pm pq) (.full (fun _ ↦ 1)) S A))
include secure extra

theorem raw_partial_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦
    raw_partial_close pm pq room ok sparse A (batch A) (Checks.of_core secure A) (extra A)

include ph small in
theorem raw_partial :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_partial_test pm pq room ok sparse batch secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
