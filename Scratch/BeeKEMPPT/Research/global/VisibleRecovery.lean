import Proofs.BeeKEM.Security.SelectLevelsNarrowLength
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

namespace BeeKEM.VisibleRecovery

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.Live
open Proofs.BeeKEM.Security.Live.Wide.Select.Levels

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}

def capacity (s : State U Ω P) (u : U) : Nat :=
  match s.group with
  | none => 1
  | some g =>
    let a := g.whole.net.issued (g.inbox u) u
    if a = ∅ then 1 else a.card

variable (D : Data U Ω P n) (s : State U Ω P) (u : U)

theorem held_length (k : Nat) :
    (D.snapshot s k u).held.length = min k (capacity s u) := by
  rcases s with ⟨seed, _ | g⟩
  · simp [Data.snapshot, Data.personalKeys, Data.pending, capacity]
  simp only [Data.snapshot, Data.personalKeys, capacity]
  split
  · simp [Data.pending]
  · rw [Network.wallet, List.length_map, LateKeys.length]

private theorem same_of_le {a b : Nat} (ab : a ≤ b)
    (h : min a (capacity s u) = min b (capacity s u)) :
    D.snapshot s a u = D.snapshot s b u := by
  have le : (D.snapshot s b u).held.length ≤ a := by
    rw [held_length, ← h]
    exact min_le_left _ _
  rw [Narrow.snapshot D s u ab, List.take_of_length_le le]

theorem same_iff (a b : Nat) :
    D.snapshot s a u = D.snapshot s b u ↔
      min a (capacity s u) = min b (capacity s u) := by
  constructor
  · intro h
    rw [← held_length D, ← held_length D, h]
  intro h
  rcases le_total a b with ab | ba
  · exact same_of_le D s u ab h
  exact (same_of_le D s u ba h.symm).symm

theorem compatible (a b : Nat) :
    D.snapshot s a u = D.snapshot s b u ↔
      let l := (D.snapshot s a u).held.length
      if l < capacity s u then b = l else l ≤ b := by
  rw [same_iff, held_length]
  dsimp
  split <;> omega

open Finset

variable {ι : Type} (allRows : Finset ι) (p m : ι → ℝ)

noncomputable def score (train : ι → ℝ) : ℝ :=
  ∑ i ∈ allRows, train i * (p i - m i)

theorem recovery :
    score allRows p m p - score allRows p m m =
      ∑ i ∈ allRows, (p i - m i)^2 := by
  rw [score, score, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem absolute_recovery (wanted : Finset ι) (sub : wanted ⊆ allRows) :
    (∑ i ∈ wanted, |p i - m i|)^2 ≤
      (wanted.card : ℝ) * (score allRows p m p - score allRows p m m) := by
  rw [recovery]
  have h := sq_sum_le_card_mul_sum_sq (s := wanted) (f := fun i ↦ |p i - m i|)
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ sq_nonneg _)) (Nat.cast_nonneg _))

#print axioms compatible
#print axioms absolute_recovery

end BeeKEM.VisibleRecovery
