module

public import Proofs.BeeKEMVariants.D1.Index.TreeLocal
public import Proofs.BeeKEMVariants.D1.Index.TreeEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open Std.DTreeMap.Internal

variable {K : Type} {origin t l r : Tree K} {k : K} {n : Nat} {v : Unit}

theorem first_bal (h : (Impl.inner n k v l r : Tree K).Balanced) :
    (first k l r).1.tree.Balanced := by
  rw [(first_spec ..).1, ← Impl.minView_tree_impl_eq_minView! (hl := h.left)
    (hr := h.right) (hlr := h.at_root)]
  exact Impl.Tree.balanced_impl _

theorem final_bal (h : (Impl.inner n k v l r : Tree K).Balanced) :
    (finalKey k l r).1.tree.Balanced := by
  rw [(finalKey_spec ..).1, ← Impl.maxView_tree_impl_eq_maxView! (hl := h.left)
    (hr := h.right) (hlr := h.at_root)]
  exact Impl.Tree.balanced_impl _

theorem first_copy (hl : l.Balanced) (hr : r.Balanced) (ol : Old origin l) (or : Old origin r)
    (k : K) : Copy origin (first k l r).1.tree (3 * (first k l r).2) := by
  induction l generalizing r k with
  | leaf => exact .reuse or
  | inner n x u a b ih _ =>
    have cl := ih hl.left hl.right ol.left ol.right x
    have patch := rotR (first_bal hl) hr cl (.reuse (c := 0) or) k
    simp only [first]
    exact patch.increase (by omega)

theorem final_copy (hl : l.Balanced) (hr : r.Balanced) (ol : Old origin l) (or : Old origin r)
    (k : K) : Copy origin (finalKey k l r).1.tree (3 * (finalKey k l r).2) := by
  induction r generalizing l k with
  | leaf => exact .reuse ol
  | inner n x u a b _ ih =>
    have cr := ih hr.left hr.right or.left or.right x
    have patch := rotL hl (final_bal hr) (.reuse (c := 0) ol) cr k
    simp only [finalKey]
    exact patch.increase (by omega)

theorem splice_copy (hl : l.Balanced) (hr : r.Balanced) (ol : Old origin l) (or : Old origin r) :
    Copy origin (splice l r).1 (3 * ((splice l r).2 + 1)) := by
  cases l with
  | leaf => exact .reuse or
  | inner m x u a b =>
    cases r with
    | leaf => exact .reuse ol
    | inner j y w c d =>
      simp only [splice]
      split
      · have out := first_copy hr.left hr.right or.left or.right y
        have patch := rotL hl (first_bal hr) (.reuse (c := 0) ol) out (first y c d).1.k
        exact patch.increase (by omega)
      · have out := final_copy hl.left hl.right ol.left ol.right x
        have patch := rotR (final_bal hl) hr out (.reuse (c := 0) or) (finalKey x a b).1.k
        exact patch.increase (by omega)

section Order

variable [LinearOrder K]

theorem add_bal (h : t.Balanced) (x : K) : (add x t).1.Balanced := by
  rw [(add_spec ..).1, ← Impl.insert_eq_insert! (h := h)]
  exact Impl.SizedBalancedTree.balanced_impl _

theorem drop_bal (h : t.Balanced) (x : K) : (dropKey x t).1.Balanced := by
  rw [(drop_spec ..).1, ← Impl.erase_eq_erase! (h := h)]
  exact Impl.SizedBalancedTree.balanced_impl _

theorem add_copy (h : t.Balanced) (old : Old origin t) (x : K) :
    Copy origin (add x t).1 (3 * (add x t).2) := by
  induction t with
  | leaf => exact .node (.nil (c := 0)) (.nil (c := 0)) (show 1 ≤ 3 by decide)
  | inner n k u l r left right =>
    rw [add]
    split <;> dsimp only
    · have patch := rotL (add_bal h.left x) h.right (left h.left old.left)
        (.reuse (c := 0) old.right) k
      exact patch.increase (by omega)
    · have patch := rotR h.left (add_bal h.right x) (.reuse (c := 0) old.left)
        (right h.right old.right) k
      exact patch.increase (by omega)
    · exact .node (.reuse (c := 0) old.left) (.reuse (c := 0) old.right) (show 1 ≤ 3 by decide)

theorem drop_copy (h : t.Balanced) (old : Old origin t) (x : K) :
    Copy origin (dropKey x t).1 (3 * (dropKey x t).2) := by
  induction t with
  | leaf => exact .nil
  | inner n k u l r left right =>
    rw [dropKey]
    split <;> dsimp only
    · have patch := rotR (drop_bal h.left x) h.right (left h.left old.left)
        (.reuse (c := 0) old.right) k
      exact patch.increase (by omega)
    · have patch := rotL h.left (drop_bal h.right x) (.reuse (c := 0) old.left)
        (right h.right old.right) k
      exact patch.increase (by omega)
    · exact splice_copy h.left h.right old.left old.right

theorem persistent (h : Valid t) (x : K) :
    Copy t (add x t).1 (3 * levels t.size) ∧ Copy t (dropKey x t).1 (3 * levels t.size) :=
  ⟨(add_copy h.bal .root x).increase (Nat.mul_le_mul_left _ (add_valid h x).2.1),
    (drop_copy h.bal .root x).increase (Nat.mul_le_mul_left _ (drop_valid h x).2.1)⟩

end Order

end BeeKEMVariants.Dynamic.RosterTree
