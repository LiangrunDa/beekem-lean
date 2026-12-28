module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPricePair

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

namespace Rules

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok

section
variable {L : FlexCase P bits m q → Nat → Nat}
    (C : FlexCase P bits m q → Rules m q) (pl : ∀ T, PolyBound (L T))
    (secure : WithRegistration S q reveal
      (fun T ↦ ((C T).encode pm pq).exactFlex pm pq (pl T) S T))
include secure

theorem flex_price_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T ((C T).expensive T.d (L T))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact Family.flex_separate_test pm pq room sparse (fun T ↦ (C T).expensive T.d (L T))
    (fun T ↦ (C T).flex_price_pair pm pq (pl T) room ok sparse T (tests T))

include ph small in
theorem flex_price_all :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T ((C T).expensive T.d (L T))) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_price_test pm pq room ok C pl secure)

end

section
variable {L : RawCase P bits m q → Nat → Nat}
    (C : RawCase P bits m q → Rules m q) (pl : ∀ A, PolyBound (L A))
    (secure : WithRegistration S q reveal
      (fun A ↦ ((C A).encode pm pq).exactRaw pm pq (pl A) S A))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (((C A).encode pm pq).exactRoot pm pq (pl A) S A))
include secure out

theorem raw_price_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A ((C A).expensive A.d (L A))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact Family.raw_separate_test pm pq room sparse (fun A ↦ (C A).expensive A.d (L A))
    (fun A ↦ (C A).raw_price_pair pm pq (pl A) room ok sparse A (tests A) (out A))

include ph small in
theorem raw_price_all :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A ((C A).expensive A.d (L A))) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_price_test pm pq room ok C pl secure out)

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
