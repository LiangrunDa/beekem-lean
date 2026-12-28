module

public import Proofs.BeeKEM.Security.SelectLevelsShareResult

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
variable (G : FlexChoice P bits m q)
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat × Bool × Bool ↦
      flexOwnerTests pm pq (Spot.always m q) (G x.1) hh S x.1 x.2))
include secure

theorem flex_owner_test :
    ∃ R : FlexCase P bits m q → Nat → Nat,
      (∀ T, Share.Conclusion (flexLaw hh S T) T.d (G T) (flexScore hh S T)
        (totalFlex hh S T.player) (flexPair hh S T) (R T)) ∧
      (Target.FlexTest hh S m q ↔ ∀ T, WindowSmall q
        (flexPair hh S T (Share.tail (flexLaw hh S T) T.d (R T)))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  choose R result using fun T : FlexCase P bits m q ↦ flex_owner_result pm pq room ok
    (G T) T sparse (fun j ↦ Checks.of_core core (T,j))
  exact ⟨R,result,flex_test_close
    (fun T ↦ flexPair hh S T (Share.tail (flexLaw hh S T) T.d (R T))) fun T ↦ (result T).2.2.2⟩

include ph small in
theorem flex_owner :
    ∃ R : FlexCase P bits m q → Nat → Nat,
      (∀ T, Share.Conclusion (flexLaw hh S T) T.d (G T) (flexScore hh S T)
        (totalFlex hh S T.player) (flexPair hh S T) (R T)) ∧
      (FlexAll hh S m q ↔ ∀ T, WindowSmall q
        (flexPair hh S T (Share.tail (flexLaw hh S T) T.d (R T)))) := by
  obtain ⟨R,done,eq⟩ := flex_owner_test pm pq room ok G secure
  exact ⟨R,done,(Target.flex_all pm ok.bits pq ph room small).trans eq⟩

end

section
variable (G : RawChoice P bits m q)
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat × Bool × Bool ↦
      rawOwnerTests pm pq (Spot.always m q) (G x.1) hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (j : Nat × Bool × Bool),
      RandomBits.Unary.Root S.S S.T q S.e (ownerRoot pm pq (Spot.always m q) (G A) hh S A j))
include secure extra

theorem raw_owner_test :
    ∃ R : RawCase P bits m q → Nat → Nat,
      (∀ A, Share.Conclusion (rawLaw hh S A) A.d (G A) (rawScore hh S A)
        (totalRaw m q h hh S A.player) (rawPair hh S A) (R A)) ∧
      (Target.RawTest hh S m q ↔ ∀ A, WindowSmall q
        (rawPair hh S A (Share.tail (rawLaw hh S A) A.d (R A)))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  choose R result using fun A : RawCase P bits m q ↦ raw_owner_result pm pq room ok
    (G A) A sparse (fun j ↦ Checks.of_core core (A,j)) (extra A)
  exact ⟨R,result,raw_test_close
    (fun A ↦ rawPair hh S A (Share.tail (rawLaw hh S A) A.d (R A))) fun A ↦ (result A).2.2.2⟩

include ph small in
theorem raw_owner :
    ∃ R : RawCase P bits m q → Nat → Nat,
      (∀ A, Share.Conclusion (rawLaw hh S A) A.d (G A) (rawScore hh S A)
        (totalRaw m q h hh S A.player) (rawPair hh S A) (R A)) ∧
      (RawAll hh S m q ↔ ∀ A, WindowSmall q
        (rawPair hh S A (Share.tail (rawLaw hh S A) A.d (R A)))) := by
  obtain ⟨R,done,eq⟩ := raw_owner_test pm pq room ok G secure extra
  exact ⟨R,done,(Target.raw_all pm ok.bits pq ph room small).trans eq⟩

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
