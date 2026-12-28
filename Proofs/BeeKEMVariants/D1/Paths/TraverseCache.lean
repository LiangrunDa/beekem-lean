module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage

variable {P W : Type} {Q M j i k : ℕ} {q b : Fin Q}

structure Cache (Q M : ℕ) (P W : Type) where
  node : Addr Q M → Option (Controller.Packet P W)
  top : ℕ → Option (Controller.Packet P W)

def Cache.empty (Q M : ℕ) (P W : Type) : Cache Q M P W :=
  ⟨fun _ ↦ none,fun _ ↦ none⟩

def store (old : Cache Q M P W) (j : ℕ) (b : Fin Q) : Patch P W → Cache Q M P W
  | [] => old
  | (o,v)::tail =>
    let t := store old j b tail
    if h : 0 < o ∧ o < M then
      {t with node := Function.update t.node (slot b ⟨o,by omega⟩) (some v)}
    else if o = M then
      {t with top := Function.update t.top j (some v)}
    else t

variable (old : Cache Q M P W) (j : ℕ) (b : Fin Q) (xs : Patch P W)

theorem store_node (lo : 0 < k) (hi : k < M) :
    (store old j b xs).node (parent M b k) =
      ((xs.lookup (M-k)).or (old.node (parent M b k))) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨o,v⟩ := e
    rw [store]
    by_cases eq : M-k = o
    · subst o
      rw [dite_eq_left (by omega)]
      simp [parent]
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
    dsimp only
    split
    · rename_i h
      have ne : parent M b k ≠ slot b ⟨o,by omega⟩ :=
        fun he ↦ eq (congrArg Fin.val (slot_inj.mp he).2)
      simp only [Function.update_of_ne ne]
      exact ih
    split <;> exact ih

theorem store_top :
    (store old j b xs).top j = (xs.lookup M).or (old.top j) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨o,v⟩ := e
    rw [store]
    by_cases eq : M = o
    · subst o
      rw [dite_eq_right (by omega),ite_eq_left rfl]
      simp
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
    dsimp only
    split
    · exact ih
    rw [ite_eq_right (Ne.symm eq)]
    exact ih

theorem store_other (ne : q ≠ b) :
    (store old j b xs).node (parent M q k) = old.node (parent M q k) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨o,v⟩ := e
    rw [store]
    dsimp only
    split
    · rename_i h
      have different : parent M q k ≠ slot b ⟨o,by omega⟩ :=
        fun he ↦ ne (slot_inj.mp he).1
      simp only [Function.update_of_ne different]
      exact ih
    split <;> exact ih

theorem store_other_top (ne : i ≠ j) : (store old j b xs).top i = old.top i := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨o,v⟩ := e
    rw [store]
    dsimp only
    split
    · exact ih
    split
    · simp only [Function.update_of_ne ne]
      exact ih
    exact ih

def stores (M : ℕ) : Patch P W → ℕ
  | [] => 0
  | (o,_)::tail => (if 0 < o ∧ o < M ∨ o = M then 1 else 0) + stores M tail

theorem stores_le (M : ℕ) (xs : Patch P W) : stores M xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons e xs ih =>
    obtain ⟨o,v⟩ := e
    rw [stores,List.length_cons]
    split <;> omega

end BeeKEMVariants.Dynamic.D1Traverse
