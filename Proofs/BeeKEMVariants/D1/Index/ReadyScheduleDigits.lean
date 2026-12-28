module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleAgenda

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {d k n w : ℕ}

def store (i : Fin w) : List (Fin w) → List (Fin w) × ℕ
  | [] => ([i],1)
  | j :: js =>
    if i < j then (i :: j :: js,1)
    else if i = j then (j :: js,1)
    else
      let next := store i js
      (j :: next.1,next.2+1)

theorem store_mem (i j : Fin w) (xs : List (Fin w)) :
    j ∈ (store i xs).1 ↔ j = i ∨ j ∈ xs := by
  induction xs with
  | nil => simp [store]
  | cons x xs ih =>
    rw [store]
    split
    · simp
    split
    · rename_i eq
      simp [eq]
    simp only [List.mem_cons,ih]
    tauto

theorem store_order (i : Fin w) {xs : List (Fin w)} (ok : xs.SortedLT) :
    (store i xs).1.SortedLT := by
  induction xs with
  | nil => simp [store,List.sortedLT_iff_pairwise]
  | cons j js ih =>
    obtain ⟨least,sorted⟩ := List.sortedLT_cons.mp ok
    rw [store]
    split
    · rename_i lt
      refine List.sortedLT_cons.mpr ⟨fun k mem ↦ ?_,ok⟩
      rcases List.mem_cons.mp mem with rfl | hit
      · exact lt
      exact lt.trans (least _ hit)
    rename_i ge
    split
    · exact ok
    rename_i ne
    refine List.sortedLT_cons.mpr ⟨fun k mem ↦ ?_,ih sorted⟩
    rcases (store_mem i k js).mp mem with rfl | hit
    · exact lt_of_le_of_ne (not_lt.mp ge) (Ne.symm ne)
    exact least _ hit

theorem store_size (i : Fin w) (xs : List (Fin w)) :
    (store i xs).1.length ≤ xs.length+1 ∧ (store i xs).2 ≤ xs.length+1 := by
  induction xs with
  | nil => simp [store]
  | cons x xs ih =>
    rw [store]
    split_ifs <;> simp only [List.length_cons] <;> omega

def digits (w : ℕ) : ℕ → ℕ → List (Fin w) × ℕ
  | 0, _ => ([],1)
  | k+1, n =>
    if hw : 0 < w then
      let rest := digits w k (n / w)
      let here := store ⟨n % w,Nat.mod_lt _ hw⟩ rest.1
      (here.1,rest.2+here.2+1)
    else ([],1)

theorem digits_mem (w k n : ℕ) (j : Fin w) :
    j ∈ (digits w k n).1 ↔ ∃ i : Fin k, j.val = n / w^i.val % w := by
  induction k generalizing n with
  | zero => simp [digits]
  | succ k ih =>
    have hw : 0 < w := Nat.zero_lt_of_lt j.isLt
    rw [digits,dite_eq_left hw]
    simp only [store_mem,Fin.ext_iff,ih,Fin.exists_fin_succ,Fin.val_zero,Fin.val_succ,
      Nat.pow_zero,Nat.div_one,Nat.pow_succ',Nat.div_div_eq_div_mul]

theorem digits_order (w k n : ℕ) : (digits w k n).1.SortedLT := by
  induction k generalizing n with
  | zero => simp [digits,List.sortedLT_iff_pairwise]
  | succ k ih =>
    rw [digits]
    split
    · exact store_order _ (ih _)
    simp [List.sortedLT_iff_pairwise]

theorem digits_size (w k n : ℕ) :
    (digits w k n).1.length ≤ k ∧ (digits w k n).2 ≤ (k+1)*(k+1) := by
  induction k generalizing n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    rw [digits,Nat.mul_succ (k+1+1),Nat.succ_mul (k+1) (k+1)]
    split
    · rename_i hw
      have prev := ih (n/w)
      have here := store_size (⟨n%w,Nat.mod_lt _ hw⟩ : Fin w) (digits w k (n/w)).1
      dsimp only
      omega
    simp only [List.length_nil]
    omega

end BeeKEMVariants.Dynamic.D1ReadySchedule
