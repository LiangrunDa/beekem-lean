module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumScore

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

structure Plan (m q : Nat → Nat) where
  source : Source m q
  budget : Nat
  scale : Nat → Nat
  poly : PolyBound scale

namespace Plan

variable (C : Plan m q)

noncomputable def table (d : Target.Selectors m q) (W : Law m) :=
  menu pm pq C.source d C.budget W C.poly

def rest (d : Target.Selectors m q) (W : Law m) :=
  residue pm pq C.source d C.budget W C.poly

theorem low (d : Target.Selectors m q) (W : Law m) (z k t)
    (yes : C.rest pm pq d W z k t) :
    Reach.event d z k t ∧ (C.scale z+1) * (hits C.source d C.budget z k t).card <
      Fintype.card (C.source.samples z k) := sub_rare pm pq _ _ _ _ _ z k t yes

end Plan

variable (ph : PolyBound h) (err : Negligible S.honestError)
include pm pq room ok ph err

theorem flex_all (C : FlexCase P bits m q → Plan m q)
    (secure : WithRegistration S q reveal (fun T ↦
      ((C T).table pm pq T.d (flexLaw hh S T)).flex (Spot.always m q) pm pq S T)) :
    FlexAll hh S m q ↔ ∀ T, Folded.RosterCases.four T.d (flexScore hh S T) ∧
      WindowSmall q (flexEvent hh S T ((C T).rest pm pq T.d (flexLaw hh S T))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  have sep := Family.flex_separate pm pq ph room ok err sparse
    (fun T ↦ (C T).rest pm pq T.d (flexLaw hh S T))
    (fun T ↦ flex_pair pm pq room ok (C T).source (C T).budget (C T).poly sparse T (tests T))
  refine ⟨fun yes T ↦ ?_,fun yes ↦ sep.mpr fun T ↦ ?_⟩
  · exact ⟨Folded.RosterCases.flex_four pm pq room sparse T
      ((Target.flex_all pm ok.bits pq ph room err).mp yes),(sep.mp yes T).2⟩
  exact ⟨Folded.RosterCases.flex_overdue pm pq room sparse T (yes T).1,(yes T).2⟩

theorem raw_all (C : RawCase P bits m q → Plan m q)
    (secure : WithRegistration S q reveal (fun A ↦
      ((C A).table pm pq A.d (rawLaw hh S A)).raw (Spot.always m q) pm pq S A))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (((C A).table pm pq A.d (rawLaw hh S A)).root (Spot.always m q) pm pq S A)) :
    RawAll hh S m q ↔ ∀ A, Folded.RosterCases.four A.d (rawScore hh S A) ∧
      WindowSmall q (rawEvent hh S A ((C A).rest pm pq A.d (rawLaw hh S A))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  have sep := Family.raw_separate pm pq ph room ok err sparse
    (fun A ↦ (C A).rest pm pq A.d (rawLaw hh S A))
    (fun A ↦ raw_pair pm pq room ok (C A).source (C A).budget (C A).poly sparse A
      (tests A) (out A))
  refine ⟨fun yes A ↦ ?_,fun yes ↦ sep.mpr fun A ↦ ?_⟩
  · exact ⟨Folded.RosterCases.raw_four pm pq room sparse A
      ((Target.raw_all pm ok.bits pq ph room err).mp yes),(sep.mp yes A).2⟩
  exact ⟨Folded.RosterCases.raw_overdue pm pq room sparse A (yes A).1,(yes A).2⟩

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
