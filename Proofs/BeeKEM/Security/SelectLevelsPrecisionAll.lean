module

public import Proofs.BeeKEM.Security.SelectLevelsPrecisionPlayers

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
variable (batch : ∀ T : FlexCase P bits m q, flexApprox hh S T)
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexPrecision x.1 (batch x.1) pm pq x.2))
include secure

theorem flex_precision_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦ ?_
  exact flex_approx_close pm pq room ok T (batch T) sparse
    (fun a ↦ Checks.of_core core (T,a))

include ph small in
theorem flex_precision :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_precision_test pm pq room ok batch secure)

end

section
variable (batch : ∀ A : RawCase P bits m q, rawApprox hh S A)
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawPrecision x.1 (batch x.1) pm pq x.2))
    (extra : ∀ A a, RandomBits.Unary.Root S.S S.T q S.e
      (precisionRoot A (batch A) pm pq a))
include secure extra

theorem raw_precision_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦ ?_
  exact raw_approx_close pm pq room ok A (batch A) sparse
    (fun a ↦ Checks.of_core core (A,a)) (extra A)

include ph small in
theorem raw_precision :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_precision_test pm pq room ok batch secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
