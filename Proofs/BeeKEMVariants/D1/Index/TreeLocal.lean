module

public import Proofs.BeeKEMVariants.D1.Index.TreeBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open Std.DTreeMap.Internal

variable {K : Type}

inductive Old (source : Tree K) : Tree K → Prop where
  | root : Old source source
  | left {n k v a b} (prev : Old source (.inner n k v a b)) : Old source a
  | right {n k v a b} (prev : Old source (.inner n k v a b)) : Old source b

inductive Copy (source : Tree K) : Tree K → Nat → Prop where
  | nil {c} : Copy source .leaf c
  | reuse {s c} (old : Old source s) : Copy source s c
  | node {n k v l r a b c} (hl : Copy source l a) (hr : Copy source r b)
      (cap : a + b + 1 ≤ c) : Copy source (.inner n k v l r) c

variable {origin t l r : Tree K} {n a b c : Nat} {k : K} {v : Unit}

theorem Copy.increase (h : Copy origin t a) (le : a ≤ b) : Copy origin t b := by
  cases h with
  | nil => exact .nil
  | reuse p => exact .reuse p
  | node hl hr cap => exact .node hl hr (cap.trans le)

theorem Copy.split (h : Copy origin (.inner n k v l r) c) :
    ∃ a b, Copy origin l a ∧ Copy origin r b ∧ a+b ≤ c := by
  cases h with
  | reuse p => exact ⟨0, 0, .reuse p.left, .reuse p.right, Nat.zero_le _⟩
  | node hl hr cap => exact ⟨_, _, hl, hr, by omega⟩

theorem Copy.single (hl : Copy origin l a) (hr : Copy origin r b) (n : Nat) (k : K) :
    Copy origin (.inner n k () l r) (a + b + 1) := .node hl hr (Nat.le_refl _)

theorem rotL (hl : l.Balanced) (hr : r.Balanced) (cl : Copy origin l a)
    (cr : Copy origin r b) (k : K) :
    Copy origin (Impl.balanceL! k () l r) (a+b+3) := by
  fun_cases Impl.balanceL! k () l r
  case case1 => exact .node (.nil (c := 0)) (.nil (c := 0)) (by omega)
  case case2 => exact .node cl cr (by omega)
  case case3 =>
    exact .node (.node (.nil (c := 0)) (.nil (c := 0)) (c := 1) (by omega))
      (.node (.nil (c := 0)) (.nil (c := 0)) (c := 1) (by omega)) (by omega)
  case case4 =>
    obtain ⟨_, _, ll, _, _⟩ := cl.split
    exact .node ll (.node (.nil (c := 0)) (.nil (c := 0)) (c := 1) (by omega)) (by omega)
  case case5 =>
    obtain ⟨_, _, ll, lr, _⟩ := cl.split
    exact .node ll ((lr.single cr _ _)) (by omega)
  case case6 => exact .node cl cr (by omega)
  case case7 =>
    obtain ⟨_, _, ll, lr, _⟩ := cl.split
    exact .node ll (lr.single cr _ _) (by omega)
  case case8 =>
    obtain ⟨_, _, ll, lr, _⟩ := cl.split
    obtain ⟨_, _, lrl, lrr, _⟩ := lr.split
    exact .node (ll.single lrl _ _) (lrr.single cr _ _) (by omega)
  case case9 | case10 =>
    have := hr.one_le
    have sizes := hl.eq
    have ratio := hl.at_root
    simp only [Impl.BalancedAtRoot, Impl.size_leaf, delta] at *
    omega
  case case11 => exact .node cl cr (by omega)

theorem rotR (hl : l.Balanced) (hr : r.Balanced) (cl : Copy origin l a)
    (cr : Copy origin r b) (k : K) :
    Copy origin (Impl.balanceR! k () l r) (a+b+3) := by
  fun_cases Impl.balanceR! k () l r
  case case1 => exact .node cl cr (by omega)
  case case2 => exact .node cl cr (by omega)
  case case3 =>
    obtain ⟨_, _, _, rr, _⟩ := cr.split
    exact .node (.node (.nil (c := 0)) (.nil (c := 0)) (c := 1) (by omega)) rr (by omega)
  case case4 =>
    exact .node (.node (.nil (c := 0)) (.nil (c := 0)) (c := 1) (by omega))
      (.node (.nil (c := 0)) (.nil (c := 0)) (c := 1) (by omega)) (by omega)
  case case5 =>
    obtain ⟨_, _, rl, rr, _⟩ := cr.split
    exact .node (cl.single rl _ _) rr (by omega)
  case case6 => exact .node cl cr (by omega)
  case case7 =>
    obtain ⟨_, _, rl, rr, _⟩ := cr.split
    exact .node (cl.single rl _ _) rr (by omega)
  case case8 =>
    obtain ⟨_, _, rl, rr, _⟩ := cr.split
    obtain ⟨_, _, rll, rlr, _⟩ := rl.split
    exact .node (cl.single rll _ _) (rlr.single rr _ _) (by omega)
  case case9 | case10 =>
    have := hl.one_le
    have sizes := hr.eq
    have ratio := hr.at_root
    simp only [Impl.BalancedAtRoot, Impl.size_leaf, delta] at *
    omega
  case case11 => exact .node cl cr (by omega)

end BeeKEMVariants.Dynamic.RosterTree
