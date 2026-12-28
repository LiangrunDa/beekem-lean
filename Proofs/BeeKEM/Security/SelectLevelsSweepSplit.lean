module

public import Proofs.BeeKEM.Security.SelectLevelsSweepResidue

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

open Attention (Isolated remaining SlowClose)

section
variable (T : FlexCase P bits m q)

noncomputable def flexPair (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (p : PublicEvent m) : Amount :=
  fun z k ↦ flexEvent hh S T (overdue T.d) z k + flexEvent hh S T p z k

omit pm pq room ok in
theorem flex_split (R : Nat → Nat) (z k : Nat) (pos : 1 ≤ k) :
    flexGreedyGap hh S T R z k =
      flexPair hh S T (remaining (flexLaw hh S T) T.d R) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)
    (overdue T.d z k) ((remaining (flexLaw hh S T) T.d R) z k)
    (fun t yes ↦ Attention.disjoint pos
      (Attention.remaining_sub (flexLaw hh S T) T.d R z k t yes))

variable (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (flexGreedy pq hh S T b))
include sparse tests

theorem flex_pair_close :
    SlowClose q (totalFlex hh S T.player)
      (fun R ↦ flexPair hh S T (remaining (flexLaw hh S T) T.d R)) :=
  (flex_greedy_close pm pq room ok T sparse tests).congr (flex_split T)

theorem flex_decompose :
    ∃ p, Isolated bits T.d (flexMass hh S T) p ∧
      Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T p z (clipped q z k)) := by
  obtain ⟨R,rise,close⟩ := (flex_pair_close pm pq room ok T sparse tests).some
  exact ⟨_,((flex_compares hh S T).isolated pm pq).mp
    (Attention.diffuse_remaining _ _ rise),close⟩

end

section
variable (A : RawCase P bits m q)

noncomputable def rawPair (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (p : PublicEvent m) : Amount :=
  fun z k ↦ rawEvent hh S A (overdue A.d) z k + rawEvent hh S A p z k

omit pm pq room ok in
theorem raw_split (R : Nat → Nat) (z k : Nat) (pos : 1 ≤ k) :
    rawGreedyGap hh S A R z k =
      rawPair hh S A (remaining (rawLaw hh S A) A.d R) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (overdue A.d z k) ((remaining (rawLaw hh S A) A.d R) z k)
    (fun t yes ↦ Attention.disjoint pos
      (Attention.remaining_sub (rawLaw hh S A) A.d R z k t yes))

variable (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (rawGreedy pq hh S A b))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b))
include sparse tests extra

theorem raw_pair_close :
    SlowClose q (totalRaw m q h hh S A.player)
      (fun R ↦ rawPair hh S A (remaining (rawLaw hh S A) A.d R)) :=
  (raw_greedy_close pm pq room ok A sparse tests extra).congr (raw_split A)

theorem raw_decompose :
    ∃ p, Isolated bits A.d (rawMass hh S A) p ∧
      Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A p z (clipped q z k)) := by
  obtain ⟨R,rise,close⟩ := (raw_pair_close pm pq room ok A sparse tests extra).some
  exact ⟨_,((raw_compares hh S A).isolated pm pq).mp
    (Attention.diffuse_remaining _ _ rise),close⟩

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
