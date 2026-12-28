module

public import Proofs.BeeKEM.Security.SelectLevelsGrowSeparate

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

open Attention (remaining SlowSmall)

theorem flex_separate_slow_test
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexGreedy pq hh S x.1 x.2)) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      SlowSmall q (fun R ↦ flexEvent hh S T (remaining (flexLaw hh S T) T.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  constructor
  · intro all T
    have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
    have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
    have late := FinalTests.flex_late pm pq room sparse all T
    have pass := all T.d T.player T.fast T.before
    rw [Phase.Private.flex_eq] at pass
    obtain ⟨U,grow,small⟩ := (flex_pair_close pm pq room ok T sparse
      (fun b ↦ Checks.of_core core (T,b))).small pass
    exact ⟨late,U,grow,fun R rise le ↦ late.cancel (small R rise le)⟩
  intro all
  refine (flex_greedy_test pm pq room ok secure).mpr fun T ↦ ?_
  obtain ⟨late,U,grow,small⟩ := all T
  exact Attention.Slowly.arbitrary ⟨U,grow,fun R rise le ↦ late.plus (small R rise le)⟩

theorem raw_separate_slow_test
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawGreedy pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat),
      RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b)) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      SlowSmall q (fun R ↦ rawEvent hh S A (remaining (rawLaw hh S A) A.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  constructor
  · intro all A
    have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
    have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
    have late := FinalTests.raw_late pm pq room sparse all A
    have pass := all A.d A.player A.fast A.before
    rw [Phase.Private.raw_eq] at pass
    obtain ⟨U,grow,small⟩ := (raw_pair_close pm pq room ok A sparse
      (fun b ↦ Checks.of_core core (A,b)) (extra A)).small pass
    exact ⟨late,U,grow,fun R rise le ↦ late.cancel (small R rise le)⟩
  intro all
  refine (raw_greedy_test pm pq room ok secure extra).mpr fun A ↦ ?_
  obtain ⟨late,U,grow,small⟩ := all A
  exact Attention.Slowly.arbitrary ⟨U,grow,fun R rise le ↦ late.plus (small R rise le)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
