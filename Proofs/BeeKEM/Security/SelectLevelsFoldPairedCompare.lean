module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedDeviation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

def sign (p : Bool → I → Bool) (i : I) : ℤ :=
  (if p true i then 1 else 0) - (if p false i then 1 else 0)

omit [Fintype I] in
theorem small (p : Bool → I → Bool) (i : I) : (sign p i)^2 ≤ 1 := by
  unfold sign
  split <;> split <;> decide

theorem total (p : Bool → I → Bool) :
    |∑ i, sign p i| = (distance p : ℤ) := by
  rw [distance]
  have eq : ∑ i, sign p i = ((yes (p true)).card : ℤ) - (yes (p false)).card := by
    simp only [sign,sum_sub_distrib,sum_boole,yes]
  rw [eq]
  rcases le_total (yes (p true)).card (yes (p false)).card with le|le
  · rw [Nat.dist_eq_sub_of_le le,Nat.cast_sub le,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast le)
  rw [Nat.dist_eq_sub_of_le_right le,Nat.cast_sub le,abs_of_nonneg]
  exact sub_nonneg.mpr (by exact_mod_cast le)

def sample (p : Bool → I → Bool) (x : Fin n → I) (b : Bool) (i : Fin n) := p b (x i)

theorem center_sum (p : Bool → I → Bool) (x : Fin n → I) :
    ∑ j, center (sign p) (x j) =
    Fintype.card I * (∑ j, sign (sample p x) j) - (n : ℤ)*(∑ i, sign p i) := by
  simp only [center,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

private theorem transfer {v w N n a : ℤ} (nonneg : 0 ≤ a)
    (big : 0 < N) (len : 0 < n) (eq : a*|N*v-n*w| ≤ N*n) :
    (a*|w| ≤ N → a*|v| ≤ 2*n) ∧ (a*|v| ≤ 2*n → a*|w| ≤ 3*N) := by
  have h₁ : a*|N*v| ≤ N*n + a*|n*w| := by
    have le := abs_add_le (N*v-n*w) (n*w)
    rw [sub_add_cancel] at le
    have val := mul_le_mul_of_nonneg_left le nonneg
    rw [mul_add] at val
    exact val.trans (add_le_add eq le_rfl)
  have h₂ : a*|n*w| ≤ N*n + a*|N*v| := by
    have le := abs_add_le (n*w-N*v) (N*v)
    rw [sub_add_cancel,abs_sub_comm] at le
    have val := mul_le_mul_of_nonneg_left le nonneg
    rw [mul_add] at val
    exact val.trans (add_le_add eq le_rfl)
  simp only [abs_mul,abs_of_pos big,abs_of_pos len,mul_left_comm a N,mul_left_comm a n] at h₁ h₂
  constructor
  · intro low
    apply le_of_mul_le_mul_left _ big
    exact (h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left low len.le))).trans_eq (by ring)
  intro low
  apply le_of_mul_le_mul_left _ len
  exact (h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left low big.le))).trans_eq (by ring)

theorem compare (pos : 0 < Fintype.card I) (hn : 0 < n) (ok : Near (sign p) a x) :
    (a*distance p ≤ Fintype.card I → a*distance (sample p x) ≤ 2*n) ∧
    (a*distance (sample p x) ≤ 2*n → a*distance p ≤ 3*Fintype.card I) := by
  rw [Near,center_sum] at ok
  have h := transfer (by positivity) (by positivity) (by positivity) ok
  rw [total,total] at h
  exact_mod_cast h

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
