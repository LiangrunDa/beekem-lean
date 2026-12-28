module

public import Proofs.BeeKEM.PPT.Frontier.CensusDifference

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Census

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors actual)
open scoped ENNReal

variable {τ : Nat → Type} {V : Phase.Private.Tagged P bits m q τ s}
    {C : Gate m q} {Y : Shelf P m q r}

variable (S T V C)

def Fits (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) (ε : ℝ) : Prop :=
  let B := scene S m q z k i j
  let A := starts S T z j
  let D := starts S V z j
  ∀ l ∈ B.selected A D (due C z k i),
    |B.contrast A l - B.contrast D l| ≤ ε * B.mass A D l

def Estimates (z : Nat) (ε : ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, Fits S T V C z k i j ε

def Agrees (z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i (j : Draws S m q z),
    let B := scene S m q z k i j
    let A := starts S T z j
    let D := starts S V z j
    ∀ l ∈ B.selected A D (due C z k i), B.contrast A l = B.contrast D l

variable {S T V C} {ε : ℝ} {k : Nat}

theorem Agrees.zero (eq : Agrees S T V C z) : Estimates S T V C z 0 := by
  intro k lo hi i j l active
  rw [eq k lo hi i j l active,sub_self,abs_zero,zero_mul]

theorem delta_bound (pos : 0 ≤ ε) (i : Wide.Slot (q z)) (j : Draws S m q z)
    (ok : Fits S T V C z k i j ε) :
    |delta S T V C z k i j| ≤ 4 * ε :=
  Board.gap_bound _ _ _ _ (fun _ h ↦ h.1.1.2) _ pos ok

theorem avg_bound {n : Nat} {f : Fin n → ℝ} {u : ℝ} (pos : 0 < n)
    (le : ∀ a, |f a| ≤ u) : |mean f| ≤ u := by
  rw [mean,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine le_trans ?_ (Lottery.Retry.mean_const pos u).le
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ ↦ le a)) (Nat.cast_nonneg n)

theorem balance_bound (nonneg : 0 ≤ ε) (ok : Estimates S T V C z ε) (hk : 1 ≤ k) :
    magnitude (balance S T V C) z k ≤ ((q z + 1 : Nat) : ℝ≥0∞) * (4 * ENNReal.ofReal ε) := by
  have bound : |balance S T V C z k| ≤ ((q z+1 : Nat) : ℝ) * (4 * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have point (i : Wide.Slot (q z)) :
        |mean (delta S T V C z (clipped q z k) i)| ≤ 4 * ε :=
      avg_bound (by exact Nat.pow_pos (by decide)) (fun j ↦ delta_bound nonneg i j
        (ok _ (clipped_pos q z hk) (clipped_le q z k) i j))
    refine (Finset.sum_le_sum (fun i _ ↦ point i)).trans_eq ?_
    simp [Wide.Slot]
  refine (ENNReal.ofReal_le_ofReal bound).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  norm_num

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
