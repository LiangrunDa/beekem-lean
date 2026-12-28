module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCodebookPair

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

namespace Codebook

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
variable {N L : FlexCase P bits m q → Nat → Nat}
    (G : ∀ T : FlexCase P bits m q, Codebook m q (N T)) (pl : ∀ T, PolyBound (L T))
    (secure : WithRegistration S q reveal
      (fun T ↦ (G T).exactFlex pm pq (pl T) S T))
include secure

theorem flex_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T ((G T).conflict T.d)) ∧
      WindowSmall q (flexEvent hh S T ((G T).high T.d (L T))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact Slice.flex_triple pm pq room sparse
    (fun T ↦ (G T).compatible T.d) (fun T ↦ (G T).light T.d (L T))
    (fun T ↦ (G T).read pm pq T.d)
    (fun T ↦ (G T).flex_pair pm pq (pl T) room ok sparse T (tests T))

include ph small in
theorem flex_all :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T ((G T).conflict T.d)) ∧
      WindowSmall q (flexEvent hh S T ((G T).high T.d (L T))) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test pm pq room ok G pl secure)

end

section
variable {N L : RawCase P bits m q → Nat → Nat}
    (G : ∀ A : RawCase P bits m q, Codebook m q (N A)) (pl : ∀ A, PolyBound (L A))
    (secure : WithRegistration S q reveal
      (fun A ↦ (G A).exactRaw pm pq (pl A) S A))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e ((G A).exactRoot pm pq (pl A) S A))
include secure out

theorem raw_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A ((G A).conflict A.d)) ∧
      WindowSmall q (rawEvent hh S A ((G A).high A.d (L A))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  exact Slice.raw_triple pm pq room sparse
    (fun A ↦ (G A).compatible A.d) (fun A ↦ (G A).light A.d (L A))
    (fun A ↦ (G A).read pm pq A.d)
    (fun A ↦ (G A).raw_pair pm pq (pl A) room ok sparse A (tests A) (out A))

include ph small in
theorem raw_all :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A ((G A).conflict A.d)) ∧
      WindowSmall q (rawEvent hh S A ((G A).high A.d (L A))) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test pm pq room ok G pl secure out)

end

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
