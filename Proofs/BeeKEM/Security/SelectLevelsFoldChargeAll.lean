module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeScore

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

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Reach (flexBook rawBook)
open RosterCases (four)

variable (ph : PolyBound h) (err : Negligible S.honestError)
include pm pq room ok ph err

section
variable (B : FlexCase P bits m q → Nat → Rules m q) (D : FlexCase P bits m q → Nat → Source m q)
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
    (flexBook hh S pq x.1 x.2).flex (Spot.always m q) pm pq S x.1))
include secure

theorem flex_separated :
    ∃ p : FlexCase P bits m q → PublicEvent m,
      (∀ T, Core (B T) (D T) (flexLaw hh S T) T.d (p T)) ∧
      (∀ T, Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T (p T) z (clipped q z k))) ∧
      (FlexAll hh S m q ↔ ∀ T, four T.d (flexScore hh S T) ∧
        WindowSmall q (flexEvent hh S T (p T))) := by
  have sparse := (Threshold.checked ok.bits secure).1
  obtain ⟨u,iso,near,_⟩ := Sampling.flex_separated pm pq room ok ph err secure
  choose p hard close using fun T : FlexCase P bits m q ↦
    flex_reduce pm pq (B T) (D T) T (iso T) (near T)
  have sep := Family.flex_separate pm pq ph room ok err sparse p close
  refine ⟨p,hard,close,fun yes T ↦ ?_,fun yes ↦ sep.mpr fun T ↦ ?_⟩
  · exact ⟨RosterCases.flex_four pm pq room sparse T
      ((Target.flex_all pm ok.bits pq ph room err).mp yes),(sep.mp yes T).2⟩
  exact ⟨RosterCases.flex_overdue pm pq room sparse T (yes T).1,(yes T).2⟩

end

section
variable (B : RawCase P bits m q → Nat → Rules m q) (D : RawCase P bits m q → Nat → Source m q)
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
    (rawBook hh S pq x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_separated :
    ∃ p : RawCase P bits m q → PublicEvent m,
      (∀ A, Core (B A) (D A) (rawLaw hh S A) A.d (p A)) ∧
      (∀ A, Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A (p A) z (clipped q z k))) ∧
      (RawAll hh S m q ↔ ∀ A, four A.d (rawScore hh S A) ∧
        WindowSmall q (rawEvent hh S A (p A))) := by
  have sparse := (Threshold.checked ok.bits secure).1
  obtain ⟨u,iso,near,_⟩ := Sampling.raw_separated pm pq room ok ph err secure out
  choose p hard close using fun A : RawCase P bits m q ↦
    raw_reduce pm pq (B A) (D A) A (iso A) (near A)
  have sep := Family.raw_separate pm pq ph room ok err sparse p close
  refine ⟨p,hard,close,fun yes A ↦ ?_,fun yes ↦ sep.mpr fun A ↦ ?_⟩
  · exact ⟨RosterCases.raw_four pm pq room sparse A
      ((Target.raw_all pm ok.bits pq ph room err).mp yes),(sep.mp yes A).2⟩
  exact ⟨RosterCases.raw_overdue pm pq room sparse A (yes A).1,(yes A).2⟩

end

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
