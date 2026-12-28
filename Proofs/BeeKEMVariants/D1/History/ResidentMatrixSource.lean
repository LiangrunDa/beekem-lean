module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixInput

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

variable (A : Board K n) (i : Fin K)

theorem ordered :
    (selections A i).sort (· ≤ ·) =
      (List.finRange n).map (fun j ↦ mark j (entry (A i j))) := by
  apply (selections A i).sortedLT_sort.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    apply (List.sortedLT_finRange n).pairwise.imp
    intro a b h
    simp only [mark,Fin.lt_def] at h ⊢
    omega
  intro z
  simp [selections]

noncomputable def cell (i : Fin K) (j : Fin n) (bit : Bool) : Request (Users K n) :=
  let addr := (schedule K n).addr (mark j (entry bit))
  Request.deliver addr.1 addr.2 ((roles K n).a i)

noncomputable def row := (List.finRange n).map fun j ↦ cell i j (A i j)

theorem row_eq :
    choices (schedule K n).addr ((roles K n).a i) ((roles K n).b i) (selections A i) ∅ = row A i := by
  simp [choices,chooseOld,ordered,fetch,row,cell,Function.comp_def]

theorem row_length : (row A i).length = n := by simp [row]

theorem row_get (j : Fin n) : (row A i)[j.val]? = some (cell i j (A i j)) := by
  simp [row]

theorem initial_eq : initial A =
    (schedule K n).initial ++ (List.finRange K).flatMap (row A) ++
      announcements (roles K n) (List.finRange K) := by
  simp only [initial,prep,Schedule.loading,selectRows,row_eq]

theorem block_length (order : List (Fin K)) :
    (order.flatMap (row A)).length = order.length*n := by
  induction order with
  | nil => simp
  | cons i rest ih =>
    rw [List.flatMap_cons,List.length_append,row_length,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem initial_cell (j : Fin n) :
    (initial A)[2 + 18*n + 12*K + i.val*n + j.val]? = some (cell i j (A i j)) := by
  let front := (schedule K n).initial ++ ((List.finRange K).take i.val).flatMap (row A)
  let rest := ((List.finRange K).drop (i.val+1)).flatMap (row A) ++
    announcements (roles K n) (List.finRange K)
  have eq : initial A = front ++ (row A i ++ rest) := by
    rw [initial_eq]
    have split := congrArg (List.flatMap (row A)) (Schedule.split i)
    rw [split]
    simp [front,rest]
  have len : front.length = 2 + 18*n + 12*K + i.val*n := by
    rw [List.length_append,(schedule K n).amount,block_length,List.length_take,
      List.length_finRange,min_eq_left i.isLt.le]
    omega
  rw [eq,List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [row_length]; exact j.isLt),row_get]

end BeeKEMVariants.Dynamic.D1ResidentMatrix
