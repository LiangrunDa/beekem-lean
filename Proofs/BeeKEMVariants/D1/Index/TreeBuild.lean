module

public import Proofs.BeeKEMVariants.D1.Index.TreeBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open Std.DTreeMap.Internal

variable {K : Type}

structure Chunk (K : Type) where
  tree : Tree K
  tail : List K
  frames : Nat

def fill : Nat → List K → Chunk K
  | 0, xs => ⟨.leaf, xs, 1⟩
  | n + 1, xs =>
    let a := fill (n / 2) xs
    match a.tail with
    | [] => ⟨a.tree, [], a.frames + 1⟩
    | k :: ys =>
      let z := fill (n - n / 2) ys
      ⟨.inner (n + 1) k () a.tree z.tree, z.tail, a.frames + z.frames + 1⟩
termination_by n _ => n

theorem halves (n : Nat) : Impl.BalancedAtRoot (n / 2) (n - n / 2) := by
  unfold Impl.BalancedAtRoot delta
  omega

theorem fill_spec (n : Nat) (xs : List K) (h : n ≤ xs.length) :
    let a := fill n xs
    a.tree.Balanced ∧ a.tree.size = n ∧ keys a.tree ++ a.tail = xs ∧
      a.tail.length + n = xs.length ∧ a.frames = 2*n + 1 := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases n with
    | zero => simp [fill, Impl.Balanced.leaf, Impl.size_leaf]
    | succ n =>
      obtain ⟨left, lsize, lkeys, llen, lc⟩ := ih (n / 2) (by omega) xs (by omega)
      cases rest : (fill (n / 2) xs).tail with
      | nil =>
        rw [rest, List.length_nil] at llen
        omega
      | cons k ys =>
        rw [rest, List.length_cons] at llen
        rw [rest] at lkeys
        obtain ⟨right, rsize, rkeys, rlen, rc⟩ := ih (n - n / 2) (by omega) ys (by omega)
        rw [fill]
        dsimp only
        rw [rest]
        dsimp only
        refine ⟨.inner left right ?_ ?_, rfl, ?_, by omega, by omega⟩
        · rw [lsize, rsize]
          exact halves _
        · omega
        · rw [keys_node, List.append_assoc, List.cons_append, rkeys, lkeys]

def build (xs : List K) : Tree K × Nat :=
  let n := xs.length
  let result := fill n xs
  (result.tree, n + 1 + result.frames)

theorem build_spec (xs : List K) :
    (build xs).1.Balanced ∧ keys (build xs).1 = xs ∧ (build xs).1.size = xs.length ∧
      (build xs).2 = 3*xs.length + 2 := by
  obtain ⟨bal, size, eq, len, cost⟩ := fill_spec xs.length xs (Nat.le_refl _)
  have tail : (fill xs.length xs).tail = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  rw [tail, List.append_nil] at eq
  dsimp only [build]
  exact ⟨bal, eq, size, by omega⟩

theorem build_valid [LinearOrder K] {xs : List K} (ord : xs.Pairwise (· < ·)) :
    Valid (build xs).1 := by
  have h := build_spec xs
  exact ⟨h.1, h.2.1.symm ▸ ord⟩

end BeeKEMVariants.Dynamic.RosterTree
