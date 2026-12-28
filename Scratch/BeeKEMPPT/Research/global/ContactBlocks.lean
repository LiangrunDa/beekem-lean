import Mathlib.Basic.Real.Basic

namespace FounderBlocks

inductive Readout (S C : Type) where
  | stop (result : ℝ)
  | old (next : S → Readout S C)
  | box (next : C → Readout S C)

namespace Readout
variable {S C : Type}

def apart (s : S) (c : C) : Readout S C → Bool → Bool → ℝ
  | .stop v, _, _ => v
  | .old f, _, q => if q then 0 else apart s c (f s) true false
  | .box f, p, _ => if p then 0 else apart s c (f c) false true

def clip (c : C) : Readout S C → ℝ
  | .stop v => v
  | .old _ => 0
  | .box f => clip c (f c)

theorem before_box (s : S) (c d : C) (t : Readout S C) :
    apart s c t true false = apart s d t true false := by
  induction t with
  | old _ ih => exact ih s
  | _ => rfl

theorem after_box (s : S) (c : C) (t : Readout S C) :
    apart s c t false true = clip c t := by
  induction t with
  | box _ ih => exact ih c
  | _ => rfl

theorem change (s : S) (c d : C) (t : Readout S C) :
    apart s c t false false - apart s d t false false = clip c t - clip d t := by
  cases t with
  | stop => rfl
  | old f =>
    change apart s c (f s) true false - apart s d (f s) true false = 0 - 0
    rw [before_box s c d,sub_self,sub_self]
  | box f =>
    change apart s c (f c) false true - apart s d (f d) false true =
        clip c (f c) - clip d (f d)
    rw [after_box,after_box]

end Readout

def first (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => if A j then first A j else j+1

theorem first_spec (A : Nat → Bool) (j : Nat) :
    first A j ≤ j ∧ (first A j = 0 ∨ A (first A j - 1) = false) ∧
      ∀ k, first A j ≤ k → k < j → A k = true := by
  induction j with
  | zero => simp [first]
  | succ j ih =>
    cases h : A j with
    | false => simp [first,h]; omega
    | true =>
      have eq : first A (j+1) = first A j := by simp [first,h]
      rw [eq]
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,fun k lo hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with less|rfl
      · exact ih.2.2 k lo less
      exact h

theorem length_bound {A : Nat → Bool} {r j D : Nat} (le : j ≤ D)
    (gap : ∀ b, b+r < D → ∃ k, b ≤ k ∧ k ≤ b+r ∧ A k = false) :
    j - first A j ≤ r := by
  by_contra bad
  obtain ⟨k,lo,hi,off⟩ := gap (first A j) (by omega)
  have on := (first_spec A j).2.2 k lo (by omega)
  exact Bool.noConfusion (on.symm.trans off)

end FounderBlocks
