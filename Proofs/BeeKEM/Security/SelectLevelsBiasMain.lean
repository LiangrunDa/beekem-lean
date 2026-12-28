module

public import Proofs.BeeKEM.Security.SelectLevelsBiasClose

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

variable {R : Nat → Nat} {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (D : Budgeted q R) (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok

section
variable (secure : Paper.Menu.Core S q reveal (flexBias (m := m) D S))
include secure

theorem flex_budgeted_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (fun z k ↦ flexPending (R z) hh S T z k) :=
  flex_test_close (fun T z k ↦ flexPending (R z) hh S T z k) (fun T ↦ flex_bias_close D T room pm pq ok
    (Checks.of_core secure T))

include ph small in
theorem flex_budgeted :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (fun z k ↦ flexPending (R z) hh S T z k) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_budgeted_test D pm pq room ok secure)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawBias (m := m) D S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (biasRoot (m := m) D S A))
include secure extra

theorem raw_budgeted_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (fun z k ↦ rawPending (R z) hh S A z k) :=
  raw_test_close (fun A z k ↦ rawPending (R z) hh S A z k) (fun A ↦ raw_bias_close D A room pm pq ok
    (Checks.of_core secure A) (extra A))

include ph small in
theorem raw_budgeted :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (fun z k ↦ rawPending (R z) hh S A z k) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_budgeted_test D pm pq room ok secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
