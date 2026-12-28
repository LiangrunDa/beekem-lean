module

public import Proofs.BeeKEM.Security.SelectLevelsHitAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open Finset

variable {t r a b N : Nat}

theorem step (x n : Nat) :
    (x+1)^(n+1) ≤ (x+1)*x^n + n*(x+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (x+1)^(n+1)*(x+1) := by rw [pow_succ _ (n+1)]
      _ ≤ ((x+1)*x^n + n*(x+1)^n)*(x+1) := Nat.mul_le_mul_right _ ih
      _ = (x+1)*x^(n+1) + n*(x+1)^(n+1) + (x+1)*x^n := by ring
      _ ≤ (x+1)*x^(n+1) + n*(x+1)^(n+1) + (x+1)*(x+1)^n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ x) n)) _
      _ = (x+1)*x^(n+1) + (n+1)*(x+1)^(n+1) := by ring

theorem block (t : Nat) : (2*t+1)^t ≤ 2*(2*t)^t := by
  have le := step (2*t) t
  rw [pow_succ, mul_comm _ (2*t+1)] at le
  have bound : (t+1)*(2*t+1)^t ≤ (2*t+1)*(2*t)^t := by
    apply Nat.le_of_add_le_add_right (b := t*(2*t+1)^t)
    convert le using 1
    ring
  exact Nat.le_of_mul_le_mul_left
    (bound.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))) (Nat.succ_pos _)

theorem keep (few : b ≤ t*r) : (2*t+1)^b ≤ 2^r*(2*t)^b := by
  have bound := Nat.pow_le_pow_left (block t) r
  rw [← pow_mul, mul_pow, ← pow_mul, ← Nat.add_sub_of_le few,pow_add,pow_add] at bound
  refine Nat.le_of_mul_le_mul_right (bound.trans ?_) (show 0 < (2*t+1)^(t*r-b) by positivity)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_succ (2*t)) _))

def factor (t r : Nat) := (2*(2*t+1))^r

theorem factor_pos (t r : Nat) : 0 < factor t r := by
  unfold factor
  positivity

theorem estimate (small : a ≤ r) (few : b ≤ t*r) (sum : a+b ≤ N) :
    (2*t+1)^N ≤ factor t r * ((2*t)^b * (2*t+1)^(N-(a+b))) := by
  have eq : (2*t+1)^N = (2*t+1)^a * (2*t+1)^b * (2*t+1)^(N-(a+b)) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le sum]
  rw [eq,factor,mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (show 0 < 2*t+1 from Nat.succ_pos _) small) (keep few))).trans_eq (by ring)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
