module

public import Proofs.BeeKEM.Security.SelectLevelsSweepSlowClose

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

open Attention (noEdit layer SlowClose)

section
variable (T : FlexCase P bits m q)

noncomputable def flexGreedy (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (b : Nat) :=
  flexNear (EditBudget.fixed pq 0) (Attention.sweep (flexLaw hh S T) T.d b) noEdit S T

noncomputable def flexGreedyGap (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (R : Nat → Nat) : Amount :=
  flexEvent hh S T (layer (flexLaw hh S T) T.d R)

theorem flex_greedy_close (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (flexGreedy pq hh S T b)) :
    SlowClose q (totalFlex hh S T.player) (flexGreedyGap hh S T) := by
  refine Attention.slowClose ?_ (fun _ _ _ ↦ rfl)
  intro b
  exact flex_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (Attention.sweep (flexLaw hh S T) T.d b) noEdit T (tests b)
    (Attention.between _ _ _) (small_on (flex_mass_zero (p := fun _ _ _ ↦ True) hh S T (fun _ _ _ _ _ _ ↦ trivial)))

end

section
variable (A : RawCase P bits m q)

noncomputable def rawGreedy (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (b : Nat) :=
  rawNear (EditBudget.fixed pq 0) (Attention.sweep (rawLaw hh S A) A.d b) noEdit S A

noncomputable def greedyRoot (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (b : Nat) :=
  nearRoot (EditBudget.fixed pq 0) (Attention.sweep (rawLaw hh S A) A.d b) noEdit S A

noncomputable def rawGreedyGap (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (R : Nat → Nat) : Amount :=
  rawEvent hh S A (layer (rawLaw hh S A) A.d R)

theorem raw_greedy_close (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (rawGreedy pq hh S A b))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b)) :
    SlowClose q (totalRaw m q h hh S A.player) (rawGreedyGap hh S A) := by
  refine Attention.slowClose ?_ (fun _ _ _ ↦ rfl)
  intro b
  exact raw_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (Attention.sweep (rawLaw hh S A) A.d b) noEdit A (tests b) (extra b)
    (Attention.between _ _ _) (small_on (raw_mass_zero (p := fun _ _ _ ↦ True) hh S A (fun _ _ _ _ _ _ ↦ trivial)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
