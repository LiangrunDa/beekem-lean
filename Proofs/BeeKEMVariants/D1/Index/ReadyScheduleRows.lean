module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleDigits

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {d k n w : ℕ}

def horner (w : ℕ) : List (Fin w) → ℕ
  | [] => 0
  | i :: is => i.val + w * horner w is

theorem horner_eq (x : Fin k → Fin w) :
    horner w ((List.finRange k).map x) = ∑ i, (x i).val * w^i.val := by
  induction k with
  | zero => simp [horner]
  | succ k ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,horner,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,Fin.val_succ,Nat.pow_zero,Nat.mul_one,Nat.pow_succ',Function.comp_apply]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Nat.mul_left_comm ..)

theorem horner_size (x : Fin k → Fin w) :
    horner w ((List.finRange k).map x) < w^k := by
  rw [horner_eq,← finFunctionFinEquiv_apply x]
  exact Fin.isLt _

def symbols (f : Probe.Row d k) (b : Probe.Bits k) (i : Fin k) := label (f i) (b i)

def row (f : Probe.Row d k) (b : Probe.Bits k) : Fin (columns d k) :=
  ⟨horner (2*d) ((List.finRange k).map (symbols f b)),
    (horner_size _).trans_le (le_max_right ..)⟩

theorem row_pos (f : Probe.Row d k) (b : Probe.Bits k) :
    (row f b).val = (finFunctionFinEquiv (symbols f b)).val := by
  rw [finFunctionFinEquiv_apply]
  exact horner_eq _

theorem row_unique {f g : Probe.Row d k} {b c : Probe.Bits k}
    (eq : row f b = row g c) : f = g ∧ b = c := by
  have same : finFunctionFinEquiv (symbols f b) = finFunctionFinEquiv (symbols g c) :=
    Fin.ext (by rw [← row_pos,← row_pos,eq])
  have digit i := label_eq.mp (congrFun (finFunctionFinEquiv.injective same) i)
  exact ⟨funext fun i ↦ (digit i).1,funext fun i ↦ (digit i).2⟩

def rows (d k : ℕ) : Input (columns d k) (2*d) :=
  fun i ↦ (digits (2*d) k i.val).1.toFinset

theorem rows_sorted (d k : ℕ) (i : Fin (columns d k)) :
    (rows d k i).sort (· ≤ ·) = (digits (2*d) k i.val).1 :=
  List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) (digits_order ..)
    (fun _ ↦ by rw [Finset.mem_sort,rows,List.mem_toFinset])

theorem rows_at (f : Probe.Row d k) (b : Probe.Bits k) :
    rows d k (row f b) = labels f b := by
  ext j
  rw [rows,List.mem_toFinset,digits_mem,row_pos,labels,Finset.mem_image]
  simp only [← finFunctionFinEquiv_symm_apply_val,Equiv.symm_apply_apply,Fin.val_inj,
    Finset.mem_univ,true_and]
  simp only [symbols,eq_comm]

theorem rows_length (d k : ℕ) (i : Fin (columns d k)) :
    (rows d k i).card ≤ k := by
  rw [rows,List.toFinset_card_of_nodup (digits_order ..).nodup]
  exact (digits_size ..).1

theorem rows_mass (d k : ℕ) : mass (rows d k) ≤ k * columns d k := by
  have lim := List.sum_le_sum (l := List.finRange (columns d k))
    (f := fun i ↦ (rows d k i).card) (g := fun _ ↦ k) (fun i _ ↦ rows_length d k i)
  simpa [mass,Nat.mul_comm] using lim

end BeeKEMVariants.Dynamic.D1ReadySchedule
