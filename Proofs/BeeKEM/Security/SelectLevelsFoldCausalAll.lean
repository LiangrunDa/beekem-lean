module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCausalApprox

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Registration

namespace Rules

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)

include pm pq room ok

section
variable (R : FlexCase P bits m q → Nat → Rules m q)
    (few : ∀ T, Approx bits T.d (flexMass hh S T) (R T))
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      (R x.1 x.2).flex (Spot.always m q) pm pq S x.1))
include few secure

theorem flex_test_approx : Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦
    flex_approx pm pq room ok sparse (R T) T (fun a ↦ tests (T,a)) (few T)

include ph small in
theorem flex_all_approx : FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test_approx pm pq room ok R few secure)

end

section
variable (R : RawCase P bits m q → Nat → Rules m q)
    (few : ∀ A, Approx bits A.d (rawMass hh S A) (R A))
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      (R x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A a, RandomBits.Unary.Root S.S S.T q S.e
      ((R A a).root (Spot.always m q) pm pq S A))
include few secure out

theorem raw_test_approx : Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦
    raw_approx pm pq room ok sparse (R A) A (fun a ↦ tests (A,a)) (out A) (few A)

include ph small in
theorem raw_all_approx : RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test_approx pm pq room ok R few secure out)

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
