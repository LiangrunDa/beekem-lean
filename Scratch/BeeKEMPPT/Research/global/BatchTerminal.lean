import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace FounderBlocks.Batch

def cost (M a b : ℕ) : ℕ → ℕ
  | 0 => M
  | d+1 => (b+1)*cost M a b d + a*M

theorem convolution (M a b d : ℕ) :
    cost M a b d = M*(1+a*d) + b * ∑ k ∈ Finset.range d, cost M a b k := by
  induction d with
  | zero => simp [cost]
  | succ d ih =>
    rw [cost, Finset.sum_range_succ, ih]
    ring

theorem first_count (M d : ℕ) :
    cost M 4 1 d + 4*M = 5*M*2^d := by
  induction d with
  | zero => simp [cost]; ring
  | succ d ih =>
    rw [cost, pow_succ, ← mul_assoc, ← ih]
    ring

theorem both_count (M d : ℕ) :
    3*cost M 2 3 d + 2*M = 5*M*4^d := by
  induction d with
  | zero => simp [cost]; ring
  | succ d ih =>
    rw [cost, pow_succ, ← mul_assoc, ← ih]
    ring

def shift (r b j u : ℕ) := r - (j-b) + (u-b)

theorem slot {r b j u : ℕ} (len : j-b ≤ r) (lo : b ≤ u) (hi : u ≤ j) :
    shift r b j u + (j-u) = r ∧ shift r b j u ≤ r ∧
    (shift r b j u = r ↔ u = j) ∧ (shift r b j u < r ↔ u < j) := by
  unfold shift
  omega

theorem next {r b j u : ℕ} (lo : b ≤ u) :
    shift r b j (u+1) = shift r b j u + 1 := by
  unfold shift
  omega

end FounderBlocks.Batch
