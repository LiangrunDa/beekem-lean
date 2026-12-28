module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceTrim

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

open Attention (Slowly Law remaining)
open FinalTests (ByGroups balanced_iff)

omit pm pq room ok in
theorem by_groups_slow {F : Spot.Score m} {d : Target.Selectors m q}
    (W : Law m) (add : ∀ z k, Spot.Additive (F z k))
    (all : ∀ i, ByGroups d F (Attention.missed d (Attention.sweep W d i))) :
    Slowly (fun R ↦ ByGroups d F (remaining W d R)) := by
  obtain ⟨U,rise,joint⟩ := FinalTests.diagonal (q := q) (F := F)
    (p := fun i ↦ Attention.missed d (Attention.sweep W d i)) (fun i ↦ (balanced_iff add d).mpr (all i))
  exact ⟨U,rise,fun R _ le ↦ (balanced_iff add d).mp
    (joint.select rise (fun z _ ↦ R z) (fun z _ _ _ ↦ le z))⟩

theorem flex_balanced_slow_test
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexGreedy pq hh S x.1 x.2)) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      ByGroups T.d (flexScore hh S T) (overdue T.d) ∧
      Slowly (fun R ↦ ByGroups T.d (flexScore hh S T) (remaining (flexLaw hh S T) T.d R)) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  constructor
  · intro yes T
    have all := FinalTests.flex_catalog pm pq room sparse yes T
    exact ⟨(all (References.empty m q)).1,
      by_groups_slow _ (flex_additive hh S T) (fun i ↦ (all _).2)⟩
  intro all
  refine (flex_separate_slow_test pm pq room ok secure).mpr fun T ↦ ?_
  obtain ⟨late,U,rise,rest⟩ := all T
  exact ⟨late.total (flex_additive hh S T),U,rise,fun R grow le ↦
    (rest R grow le).total (flex_additive hh S T)⟩

theorem raw_balanced_slow_test
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawGreedy pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat),
      RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b)) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      ByGroups A.d (rawScore hh S A) (overdue A.d) ∧
      Slowly (fun R ↦ ByGroups A.d (rawScore hh S A) (remaining (rawLaw hh S A) A.d R)) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  constructor
  · intro yes A
    have all := FinalTests.raw_catalog pm pq room sparse yes A
    exact ⟨(all (References.empty m q)).1,
      by_groups_slow _ (raw_additive hh S A) (fun i ↦ (all _).2)⟩
  intro all
  refine (raw_separate_slow_test pm pq room ok secure extra).mpr fun A ↦ ?_
  obtain ⟨late,U,rise,rest⟩ := all A
  exact ⟨late.total (raw_additive hh S A),U,rise,fun R grow le ↦
    (rest R grow le).total (raw_additive hh S A)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
