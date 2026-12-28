module

public import Proofs.BeeKEMVariants.D1.Machine.PoolFast

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

abbrev T (M : ℕ) := RosterTree.Tree (Key M)

def left : Changes M → Changes M
  | .skip => .skip
  | .node l _ _ => l

def right : Changes M → Changes M
  | .skip => .skip
  | .node _ _ r => r

inductive Mark (old : T M) : T M → Changes M → ℕ → Prop where
  | leaf {c : ℕ} : Mark old .leaf .skip c
  | reuse {t c} (h : RosterTree.Old old t) : Mark old t .skip c
  | node {l r x y} {n a b c : ℕ} {k : Key M}
      (hl : Mark old l x a) (hr : Mark old r y b) (bound : a+b+1 ≤ c) :
      Mark old (.inner n k () l r) (.node x (row n k l r) y) c

variable {old t l r : T M} {k : Key M} {x y d : Changes M}

theorem Mark.grow (h : Mark old t d a) (le : a ≤ b) : Mark old t d b := by
  cases h with
  | leaf => exact .leaf
  | reuse p => exact .reuse p
  | node l r c => exact .node l r (c.trans le)

theorem Mark.split (h : Mark old (.inner n k () l r) d c) :
    ∃ a b, Mark old l (left d) a ∧ Mark old r (right d) b ∧ a+b ≤ c := by
  cases h with
  | reuse p => exact ⟨0,0,.reuse p.left,.reuse p.right,Nat.zero_le _⟩
  | node hl hr bound => exact ⟨_,_,hl,hr,by omega⟩

theorem Mark.delta (h : Mark old t d c) : Delta old t d c := by
  induction h with
  | leaf => exact ⟨Nat.zero_le _,List.Subset.refl _,fun _ he ↦ Or.inl he⟩
  | reuse same =>
    exact ⟨Nat.zero_le _,List.nil_subset _,fun _ he ↦ Or.inr (D1Pool.old_subset same he)⟩
  | node _ _ bound hl hr =>
    refine ⟨?_,?_,?_⟩
    · have := hl.size
      have := hr.size
      rw [Changes.list,List.length_append,List.length_cons]
      omega
    · intro e he
      simp only [Changes.list,layout,List.mem_append,List.mem_cons] at he ⊢
      exact he.imp (fun h ↦ hl.sub h) (fun h ↦ h.imp_right (fun m ↦ hr.sub m))
    · intro e he
      simp only [Changes.list,layout,List.mem_append,List.mem_cons] at he ⊢
      rcases he with a | b | c
      · exact (hl.cover _ a).imp_left Or.inl
      · exact Or.inl (Or.inr (Or.inl b))
      · exact (hr.cover _ c).imp_left fun z ↦ Or.inr (Or.inr z)

structure Part (M : ℕ) where
  tree : T M
  log : Changes M
  made : ℕ
  reads : ℕ

def ref (t : T M) (d : Changes M) : Part M := ⟨t,d,0,0⟩

def nil : Part M := ref .leaf .skip

def fork (n : ℕ) (k : Key M) (l r : Part M) : Part M :=
  ⟨.inner n k () l.tree r.tree,
    .node l.log (row n k l.tree r.tree) r.log,
    l.made+r.made+1,l.reads+r.reads+2⟩

def probe (t : T M) (f : T M → Part M) : Part M :=
  let z := f t
  {z with reads := z.reads+1}

structure Rotation (old target : T M) (c : ℕ) (o : Part M) : Prop where
  eq : o.tree = target
  log : Mark old target o.log c
  made : o.made ≤ 3
  reads : o.reads ≤ 12

end BeeKEMVariants.Dynamic.D1Dirty
