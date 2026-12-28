module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadRange

@[expose] public section

namespace BeeKEMVariants.Dynamic.PriceWidth

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def upper (M T p b : ℕ) :=
  max (Meta.maxMain M T (payload p b (2*M) true)) (Meta.maxAux M (T+1))

def bound (M T p b : ℕ) := Meta.width (upper M T p b)

variable {M T p b i d n : ℕ}

theorem payload_le (p b : ℕ) (live : Bool) (room : d ≤ 2*M) :
    payload p b d live ≤ payload p b (2*M) true := by
  unfold payload
  exact Nat.add_le_add (Nat.mul_le_mul_right _ room)
    (Nat.mul_le_mul_right _ (by cases live <;> decide))

theorem main (p b : ℕ) (live : Bool) (early : i ≤ T) (room : d ≤ 2*M) :
    Meta.width (Meta.maxMain M i (payload p b d live)) ≤ bound M T p b :=
  Meta.width_mono ((max_le_max (payload_le p b live room)
    (max_le_max le_rfl (Nat.add_le_add_right early 2))).trans (le_max_left ..))

theorem aux (M p b : ℕ) (early : n ≤ T+1) :
    Meta.width (Meta.maxAux M n) ≤ bound M T p b :=
  Meta.width_mono ((max_le_max le_rfl
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 early) 5)).trans (le_max_right ..))

theorem width_eq (n : ℕ) : Meta.width n = 2*Nat.clog 2 (n+1)+1 := by
  have size : n.size = Nat.clog 2 (n+1) :=
    Nat.le_antisymm (Nat.size_le.mpr (Nat.le_pow_clog (by decide) (n+1)))
      (Nat.clog_le_of_le_pow (Nat.lt_size_self n))
  rw [Meta.width,size]

theorem payload_log (M p b : ℕ) :
    payload p b (2*M) true + 1 ≤ 32 * ((M+1) * (p+b+1)) := by
  simp only [payload,Bool.toNat_true,Nat.one_mul]
  nlinarith [Nat.zero_le (M*p),Nat.zero_le (M*b)]

theorem upper_log (M T p b : ℕ) :
    upper M T p b + 1 ≤ 32 * max ((M+1)*(p+b+1)) (T+1) := by
  let R := max ((M+1)*(p+b+1)) (T+1)
  have left : (M+1)*(p+b+1) ≤ R := le_max_left ..
  have right : T+1 ≤ R := le_max_right ..
  have field : M+1 ≤ R := (Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos _)).trans left
  have msg := (payload_log M p b).trans (Nat.mul_le_mul_left 32 left)
  unfold upper Meta.maxMain Meta.maxAux
  change _ ≤ 32 * R
  omega

theorem log_bound (M T p b : ℕ) :
    bound M T p b ≤ 11 + 2 * max (Nat.clog 2 (M+1) + Nat.clog 2 (p+b+1))
      (Nat.clog 2 (T+1)) := by
  let K := max (Nat.clog 2 (M+1) + Nat.clog 2 (p+b+1)) (Nat.clog 2 (T+1))
  have product : (M+1)*(p+b+1) ≤ 2^K := by
    apply (Nat.mul_le_mul (Nat.le_pow_clog (b := 2) (by decide) _)
      (Nat.le_pow_clog (b := 2) (by decide) _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (le_max_left ..)
  have elapsed : T+1 ≤ 2^K := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have limit : Nat.clog 2 (upper M T p b+1) ≤ 5+K := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact (upper_log M T p b).trans (Nat.mul_le_mul_left 32 (max_le product elapsed))
  rw [bound,width_eq]
  change _ ≤ 11+2*K
  omega

end BeeKEMVariants.Dynamic.PriceWidth
