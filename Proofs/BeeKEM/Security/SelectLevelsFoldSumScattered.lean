module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumAll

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

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Reach (flexBook rawBook)
open Folded.RosterCases (four)

variable (ph : PolyBound h) (err : Negligible S.honestError)
include pm pq room ok ph err

section
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
    (flexBook hh S pq x.1 x.2).flex (Spot.always m q) pm pq S x.1))
include secure

theorem flex_separated :
    ∃ p : FlexCase P bits m q → PublicEvent m,
      (∀ T, Scattered (flexLaw hh S T) T.d (p T)) ∧
      (∀ T, Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T (p T) z (clipped q z k))) ∧
      (FlexAll hh S m q ↔ ∀ T, four T.d (flexScore hh S T) ∧
        WindowSmall q (flexEvent hh S T (p T))) := by
  obtain ⟨p,iso,close,eq⟩ :=
    Folded.RosterCases.flex_separated pm pq room ok ph err secure
  exact ⟨p,fun T ↦ (isolated_iff pm pq (flex_compares hh S T)).mp (iso T),close,eq⟩

theorem flex_adequate (okD : ∀ T : FlexCase P bits m q, Adequate (flexLaw hh S T) T.d) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, four T.d (flexScore hh S T) :=
  Folded.RosterCases.flex_all pm pq room ok ph err secure
    (fun T ↦ (visible_iff pm pq (flex_compares hh S T)).mpr (okD T))

theorem flex_balanced (okD : ∀ T : FlexCase P bits m q, Balanced (flexLaw hh S T) T.d) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, four T.d (flexScore hh S T) :=
  flex_adequate pm pq room ok ph err secure (fun T ↦ (okD T).adequate pm pq)

end

section
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
    (rawBook hh S pq x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_separated :
    ∃ p : RawCase P bits m q → PublicEvent m,
      (∀ A, Scattered (rawLaw hh S A) A.d (p A)) ∧
      (∀ A, Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A (p A) z (clipped q z k))) ∧
      (RawAll hh S m q ↔ ∀ A, four A.d (rawScore hh S A) ∧
        WindowSmall q (rawEvent hh S A (p A))) := by
  obtain ⟨p,iso,close,eq⟩ :=
    Folded.RosterCases.raw_separated pm pq room ok ph err secure out
  exact ⟨p,fun A ↦ (isolated_iff pm pq (raw_compares hh S A)).mp (iso A),close,eq⟩

theorem raw_adequate (okD : ∀ A : RawCase P bits m q, Adequate (rawLaw hh S A) A.d) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, four A.d (rawScore hh S A) :=
  Folded.RosterCases.raw_all pm pq room ok ph err secure out
    (fun A ↦ (visible_iff pm pq (raw_compares hh S A)).mpr (okD A))

theorem raw_balanced (okD : ∀ A : RawCase P bits m q, Balanced (rawLaw hh S A) A.d) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, four A.d (rawScore hh S A) :=
  raw_adequate pm pq room ok ph err secure out (fun A ↦ (okD A).adequate pm pq)

end

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
