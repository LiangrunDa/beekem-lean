module

public import Std.Data.DTreeMap.Internal.Lemmas
public import Mathlib.Data.List.Sort

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open Std.DTreeMap.Internal

abbrev Tree (K : Type) := Impl K (fun _ ↦ Unit)

variable {K : Type} {t l r : Tree K} {k : K} {n : Nat}

def keys (t : Tree K) : List K := t.toListModel.map (·.fst)

theorem keys_std (t : Tree K) : keys t = t.keys := by
  rw [Impl.keys_eq_keys, Std.Internal.List.keys_eq_map]
  rfl

@[simp] theorem keys_leaf : keys (.leaf : Tree K) = [] := rfl

@[simp] theorem keys_node (n : Nat) (k : K) {v : Unit} (l r : Tree K) :
    keys (.inner n k v l r) = keys l ++ k :: keys r := by
  simp [keys]

theorem keys_size (bal : t.Balanced) : (keys t).length = t.size := by
  induction bal with
  | leaf => rfl
  | inner hl hr _ eq ihl ihr =>
    simp only [keys_node, List.length_append, List.length_cons, Impl.size_inner, ihl, ihr]
    omega

def height : Tree K → Nat
  | .leaf => 0
  | .inner _ _ _ left right => max (height left) (height right) + 1

theorem child_bound (bal : (Impl.inner n k () l r : Tree K).Balanced) :
    4 * (l.size + 1) ≤ 3 * (n + 1) ∧ 4 * (r.size + 1) ≤ 3 * (n + 1) := by
  have sizes := bal.eq
  have ratio := bal.at_root
  unfold Impl.BalancedAtRoot delta at ratio
  omega

theorem cube_step {h a b : Nat} (prev : 2^h ≤ a^3) (ratio : 4*a ≤ 3*b) :
    2^(h + 1) ≤ b^3 := by
  have cubes := Nat.pow_le_pow_left ratio 3
  rw [Nat.mul_pow, Nat.mul_pow] at cubes
  rw [Nat.pow_succ]
  omega

theorem height_cube (bal : t.Balanced) : 2^(height t) ≤ (t.size + 1)^3 := by
  induction bal with
  | leaf => exact Nat.le_refl 1
  | @inner n k v l r hl hr ratio eq ihl ihr =>
    obtain ⟨left, right⟩ := child_bound
      (show (Impl.inner n k () l r : Tree K).Balanced from .inner hl hr ratio eq)
    rw [height, Impl.size_inner]
    rcases Nat.le_total (height l) (height r) with le | le
    · rw [max_eq_right le]
      exact cube_step ihr right
    · rw [max_eq_left le]
      exact cube_step ihl left

def levels (n : Nat) : Nat := 3 * ((n + 1).log2 + 1)

theorem height_log (bal : t.Balanced) : height t + 1 ≤ levels t.size := by
  have strict : (t.size + 1)^3 < 2^(levels t.size) := by
    rw [levels, Nat.mul_comm 3, Nat.pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  have pow := (height_cube bal).trans_lt strict
  exact Nat.lt_of_not_ge fun ge ↦ pow.not_ge (Nat.pow_le_pow_right (by decide) ge)

theorem levels_mono {a b : Nat} (le : a ≤ b) : levels a ≤ levels b := by
  have logs : (a + 1).log2 ≤ (b + 1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero _)).mpr
      ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_succ le))
  unfold levels
  omega

section Order

variable [LinearOrder K]

structure Valid (t : Tree K) : Prop where
  bal : t.Balanced
  order : (keys t).Pairwise (· < ·)

theorem Valid.wf (h : Valid t) : t.WF := by
  apply Impl.WF.wf h.bal
  intro _
  rw [Impl.SameKeys.ordered_iff_pairwise_keys]
  exact h.order.imp fun {_ _} lt ↦ compare_lt_iff_lt.mpr lt

theorem valid_of_wf (h : t.WF) : Valid t := by
  refine ⟨h.balanced, ?_⟩
  rw [keys_std]
  exact (Impl.ordered_keys h).imp fun {_ _} lt ↦ compare_lt_iff_lt.mp lt

theorem empty_valid : Valid (.leaf : Tree K) := ⟨.leaf, .nil⟩

theorem insert_valid (h : Valid t) (x : K) : Valid (Impl.insert! x () t) :=
  valid_of_wf h.wf.insert!

theorem erase_valid (h : Valid t) (x : K) : Valid (Impl.erase! x t) :=
  valid_of_wf h.wf.erase!

theorem insert_keys (h : Valid t) (x y : K) :
    y ∈ keys (Impl.insert! x () t) ↔ y = x ∨ y ∈ keys t := by
  rw [keys_std, keys_std, Impl.mem_keys (insert_valid h x).wf,
    Impl.mem_keys h.wf, Impl.mem_insert! h.wf, compare_eq_iff_eq, eq_comm]

theorem erase_keys (h : Valid t) (x : K) :
    keys (Impl.erase! x t) = (keys t).erase x := by
  apply List.Pairwise.eq_of_mem_iff (erase_valid h x).order (h.order.erase x)
  intro y
  rw [h.order.nodup.mem_erase_iff, keys_std, keys_std, Impl.mem_keys (erase_valid h x).wf,
    Impl.mem_keys h.wf, Impl.mem_erase! h.wf, ne_eq, compare_eq_iff_eq, eq_comm]

theorem ordered_insert (h : Valid t) (x : K)
    (ord : ((keys t).orderedInsert (· ≤ ·) x).Pairwise (· < ·)) :
    keys (Impl.insert! x () t) = (keys t).orderedInsert (· ≤ ·) x := by
  apply List.Pairwise.eq_of_mem_iff (insert_valid h x).order ord
  intro y
  rw [List.mem_orderedInsert, insert_keys h]

end Order

end BeeKEMVariants.Dynamic.RosterTree
