module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSamplePlayers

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

namespace ByPrefix

open Registration
open Adaptive.Learning (Scheme)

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
variable {L : FlexCase P bits m q → Nat → Nat}
    (B : FlexCase P bits m q → Rules m q) (pl : ∀ T, PolyBound (L T))
    (freq : ∀ T, FlexOK hh S (B T) (L T) T)
    (secure : WithRegistration S q reveal (fun T ↦
      (flexRules hh S (B T) (L T) T pm pq (pl T)).flex (Spot.always m q) pm pq S T))
include freq secure

theorem flex_test : Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦
    flex_close pm pq (pl T) room ok sparse (B T) T (freq T) (tests T)

include ph small in
theorem flex_all : FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test pm pq room ok B pl freq secure)

end

section
variable {L : RawCase P bits m q → Nat → Nat}
    (B : RawCase P bits m q → Rules m q) (pl : ∀ A, PolyBound (L A))
    (freq : ∀ A, RawOK hh S (B A) (L A) A)
    (secure : WithRegistration S q reveal (fun A ↦
      (rawRules hh S (B A) (L A) A pm pq (pl A)).raw (Spot.always m q) pm pq S A))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      ((rawRules hh S (B A) (L A) A pm pq (pl A)).root (Spot.always m q) pm pq S A))
include freq secure out

theorem raw_test : Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦
    raw_close pm pq (pl A) room ok sparse (B A) A (freq A) (tests A) (out A)

include ph small in
theorem raw_all : RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test pm pq room ok B pl freq secure out)

end

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
