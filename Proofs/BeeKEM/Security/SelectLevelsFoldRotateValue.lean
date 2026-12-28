module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRotateRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

namespace Rotation

variable {r t : Nat}

variable {y : Row I n}

def value (p : Bool → I → Bool) (x : Fin n → I) := ∑ i, sign p (x i)

theorem near_value (h : Near (sign p) a x) :
    (a : ℤ) * |Fintype.card I * value p x - n * ∑ i, sign p i| ≤
      (Fintype.card I : ℤ)*n := by
  rw [Near,center_sum] at h
  exact h

private theorem pair_abs {a m u v : ℤ} (ha : 0 ≤ a) (hu : a*|u| ≤ m) (hv : a*|v| ≤ m) :
    a*|u+v| ≤ 2*m := by
  have le := mul_le_mul_of_nonneg_left (abs_add_le u v) ha
  rw [mul_add] at le
  exact (le.trans (add_le_add hu hv)).trans_eq (two_mul m).symm

theorem plus (pos : 0 < Fintype.card I) (hn : 0 < n)
    (near : y ∉ bad p a n) (low : a*distance p ≤ Fintype.card I) :
    (a : ℤ)*|value p y.1 + value p y.2| ≤ 4*n := by
  have point {x : Fin n → I} (ok : Near (sign p) a x) :
      (a : ℤ)*|value p x| ≤ 2*n := by
    change (a : ℤ)*|∑ i, sign (sample p x) i| ≤ 2*n
    rw [total]
    exact_mod_cast (compare pos hn ok).1 low
  obtain ⟨left,right⟩ := good.mp near
  exact (pair_abs (by positivity) (point left) (point right)).trans_eq (by ring)

theorem minus (pos : 0 < Fintype.card I) (near : y ∉ bad p a n) :
    (a : ℤ)*|value p y.1 - value p y.2| ≤ 2*n := by
  obtain ⟨left,right⟩ := good.mp near
  have b := near_value right
  rw [← abs_neg] at b
  have h := pair_abs (by positivity) (near_value left) b
  have eq (N v w r : ℤ) : N*v-r + -(N*w-r) = N*(v-w) := by ring
  rw [eq,abs_mul,abs_of_pos (by exact_mod_cast pos : 0 < (Fintype.card I : ℤ)),
    mul_left_comm] at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : 0 < (Fintype.card I : ℤ))
  exact h.trans_eq (by ring)

theorem back (hn : 0 < n) (near : y ∉ bad p a n)
    (pass : (a : ℤ)*|value p y.1 + value p y.2| ≤ 4*n) :
    a*distance p ≤ 3*Fintype.card I := by
  obtain ⟨left,right⟩ := good.mp near
  have h := pair_abs (by positivity) (near_value left) (near_value right)
  have eq (N v w r t : ℤ) : N*v-r*t + (N*w-r*t) = N*(v+w) - 2*r*t := by ring
  rw [eq,abs_sub_comm] at h
  let N : ℤ := Fintype.card I
  have le := mul_le_mul_of_nonneg_left (abs_add_le
    (2*(n : ℤ)*(∑ i, sign p i) - N*(value p y.1 + value p y.2))
    (N*(value p y.1 + value p y.2))) (by positivity : (0 : ℤ) ≤ a)
  rw [sub_add_cancel,mul_add] at le
  have val := le.trans (add_le_add h
    (show (a : ℤ) * |N*(value p y.1 + value p y.2)| ≤ N*(4*n) by
      have hN : 0 ≤ N := by dsimp [N]; positivity
      rw [abs_mul,abs_of_nonneg hN,mul_left_comm]
      exact mul_le_mul_of_nonneg_left pass hN))
  rw [abs_mul,abs_of_pos (by positivity : (0 : ℤ) < 2*n),total,mul_left_comm] at val
  suffices (a : ℤ)*distance p ≤ 3*(Fintype.card I : ℤ) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℤ) < 2*n)
  exact val.trans_eq (by dsimp [N]; ring)

end Rotation

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
