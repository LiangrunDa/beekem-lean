module

public import Proofs.BeeKEM.PPT.Frontier.RangesBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels Levels.Online
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Ranges

variable {M Q d : Nat}

private theorem pair_lt {x a y b : Nat} (hx : x < a) (hy : y < b) : x + a*y < a*b := by
  calc
    _ < a + a*y := Nat.add_lt_add_right hx _
    _ = a * (y+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hy

private theorem head_eq {x a : Nat} (hx : x < a) (y : Nat) : (x+a*y) % a = x :=
  (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt hx)

private theorem rem_eq {x a : Nat} (hx : x < a) (y : Nat) : (x+a*y) / a = y := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx),Nat.div_eq_of_lt hx,Nat.zero_add]

theorem prepend {n t : Nat} (ht : t < n) (v : RunBook.Atom M Q) :
    ∃ j, j < radix M Q * n ∧ atom M Q j = v ∧ j / radix M Q = t := by
  rcases v with ⟨a,b,u,l,r⟩
  let z := a.val+(M+1)*(b.toNat+2*(u.val+(Q+2)*(l.val+(Q+2)*(r.val+(Q+2)*t))))
  have bit : b.toNat < 2 := by cases b <;> decide
  refine ⟨z,?_,?_,?_⟩
  · rw [radix,Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,Nat.mul_assoc]
    exact pair_lt a.isLt (pair_lt bit (pair_lt u.isLt (pair_lt l.isLt (pair_lt r.isLt ht))))
  · simp only [atom,z,head_eq a.isLt,rem_eq a.isLt,head_eq bit,rem_eq bit,
      head_eq u.isLt,rem_eq u.isLt,head_eq l.isLt,rem_eq l.isLt,head_eq r.isLt]
    cases b <;> rfl
  · simp only [radix,z,← Nat.div_div_eq_div_mul,rem_eq a.isLt,rem_eq bit,
      rem_eq u.isLt,rem_eq l.isLt,rem_eq r.isLt]

theorem onto (v : RunBook.Word M Q d) : ∃ j : Fin (width M Q d), book M Q d j.val = v := by
  induction d with
  | zero => exact ⟨⟨0,by simp [width]⟩, funext fun x ↦ Fin.elim0 x⟩
  | succ d ih =>
    obtain ⟨t,found⟩ := ih (Fin.tail v)
    obtain ⟨j,small,hd,tl⟩ := prepend t.isLt (v 0)
    rw [width, pow_succ']
    refine ⟨⟨j,small⟩,?_⟩
    change book M Q (d+1) j = v
    rw [book,hd,tl,found,Fin.cons_self_tail]

end Ranges

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
