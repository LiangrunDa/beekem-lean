module

public import Proofs.BeeKEM.Security.SelectLevelsDensityDirectory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover

open Finset

variable {α β : Type} [DecidableEq α] {s a n p B L d : Nat}
    {D T : Finset α} {H : β → Finset α}

theorem scaled_desc (le : B*a ≤ n) (pos : 0 < B) (s : Nat) :
    B^s * a.descFactorial s ≤ n.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have step : B * (a-s) ≤ n-s := by
      rw [Nat.mul_sub]
      have ge := Nat.le_mul_of_pos_left s pos
      omega
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ']
    exact (mul_mul_mul_comm B (B^s) (a-s) (a.descFactorial s)).le.trans (Nat.mul_le_mul step ih)

theorem scaled_choose (le : B*a ≤ n) (pos : 0 < B) (s : Nat) :
    B^s * a.choose s ≤ n.choose s := by
  have bound := scaled_desc le pos s
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_left_comm] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.factorial_pos _)

theorem choose_block (pos : 0 < B) (s : Nat) : (B*s).choose s ≤ (4*B)^s := by
  have lo := Nat.le_mul_of_pos_left s pos
  have term : (2*B)^(B*s-s) * (B*s).choose s ≤ (1+2*B)^(B*s) := by
    rw [add_pow]
    simp only [one_pow,one_mul,Nat.cast_id]
    exact single_le_sum (f := fun j ↦ (2*B)^(B*s-j) * (B*s).choose j)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le lo))
  rw [add_comm 1] at term
  have bound := term.trans (Biased.keep (t := B) (r := s) le_rfl)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*B)^(B*s-s) by positivity)
  refine bound.trans_eq ?_
  rw [show 4*B = 2*(2*B) by ring,mul_pow 2 (2*B),← mul_assoc, mul_comm _ (2^s),
    mul_assoc,← pow_add,Nat.sub_add_cancel lo]

theorem few_hits (pos : 0 < B) (le : 8*B*a ≤ n) (s : Nat) :
    2^s * (a.choose s * ((B*s).choose s)) ≤ n.choose s := by
  calc
    _ ≤ 2^s * (a.choose s * (4*B)^s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (choose_block pos _))
    _ = (8*B)^s * a.choose s := by
      rw [show 8*B = 2*(4*B) by ring,mul_pow 2 (4*B)]
      ac_rfl
    _ ≤ _ := scaled_choose le (by positivity) s

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover
