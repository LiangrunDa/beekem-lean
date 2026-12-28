module

public import Proofs.BeeKEM.Security.SelectLevelsSweepPlayers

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

open Attention (Isolated remaining OftenSmall)

section
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexGreedy pq hh S x.1 x.2))
include secure

theorem flex_greedy_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      OftenSmall q (fun R ↦ flexPair hh S T (remaining (flexLaw hh S T) T.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq (T : FlexCase P bits m q) : UniformSmall (flexKI S hh T.player) ↔
      OftenSmall q (fun R ↦ flexPair hh S T (remaining (flexLaw hh S T) T.d R)) := by
    rw [Phase.Private.flex_eq,(flex_pair_close pm pq room ok T sparse
      (fun b ↦ Checks.of_core core (T,b))).iff_often]
  constructor
  · exact fun all T ↦ (eq T).mp (all T.d T.player T.fast T.before)
  intro all d σ T fast before
  exact (eq ⟨σ,d,T,fast,before⟩).mpr (all _)

end

section
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawGreedy pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat), RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b))
include secure extra

theorem raw_greedy_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      OftenSmall q (fun R ↦ rawPair hh S A (remaining (rawLaw hh S A) A.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq (A : RawCase P bits m q) : UniformSmall (rawKI S hh A.player q) ↔
      OftenSmall q (fun R ↦ rawPair hh S A (remaining (rawLaw hh S A) A.d R)) := by
    rw [Phase.Private.raw_eq,(raw_pair_close pm pq room ok A sparse
      (fun b ↦ Checks.of_core core (A,b)) (extra A)).iff_often]
  constructor
  · exact fun all A ↦ (eq A).mp (all A.d A.player A.fast A.before)
  intro all d σ A fast before
  exact (eq ⟨σ,d,A,fast,before⟩).mpr (all _)

end

include ph small

section
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexGreedy pq hh S x.1 x.2))
include secure
theorem flex_greedy :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      OftenSmall q (fun R ↦ flexPair hh S T (remaining (flexLaw hh S T) T.d R)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_greedy_test pm pq room ok secure)

theorem flex_isolated :
    ∃ p : FlexCase P bits m q → PublicEvent m,
      (∀ T, Isolated bits T.d (flexMass hh S T) (p T)) ∧
      (∀ T, Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T (p T) z (clipped q z k))) ∧
      (FlexAll hh S m q ↔ ∀ T, WindowSmall q (flexPair hh S T (p T))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  choose p iso close using fun T : FlexCase P bits m q ↦ flex_decompose pm pq room ok T sparse
    (fun b ↦ Checks.of_core core (T,b))
  exact ⟨p,iso,close,(Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test_close (fun T ↦ flexPair hh S T (p T)) close)⟩

end

section
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawGreedy pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat), RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b))
include secure extra
theorem raw_greedy :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      OftenSmall q (fun R ↦ rawPair hh S A (remaining (rawLaw hh S A) A.d R)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_greedy_test pm pq room ok secure extra)

theorem raw_isolated :
    ∃ p : RawCase P bits m q → PublicEvent m,
      (∀ A, Isolated bits A.d (rawMass hh S A) (p A)) ∧
      (∀ A, Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A (p A) z (clipped q z k))) ∧
      (RawAll hh S m q ↔ ∀ A, WindowSmall q (rawPair hh S A (p A))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  choose p iso close using fun A : RawCase P bits m q ↦ raw_decompose pm pq room ok A sparse
    (fun b ↦ Checks.of_core core (A,b)) (extra A)
  exact ⟨p,iso,close,(Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test_close (fun A ↦ rawPair hh S A (p A)) close)⟩

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
