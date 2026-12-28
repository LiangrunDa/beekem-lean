module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Wave

variable {U : Type} {P : Suite} {a b u x y : U} {xs us work : List U}
    {d r c k e j : Nat} {g : DAG} {s v : View} {qs : List (Query U)}

structure Row (U : Type) where
  who : U
  op : Nat
  ctr : Nat
  prior : View

namespace Row

variable (b : Row U)

def snapshot (r : Nat) := b.prior ∪ Finset.Ico b.op (b.op + r)

def entries (r : Nat) : List (Query U) :=
  turns b.who b.op r ++ [.compromise b.who (b.snapshot r), .update b.who (b.op + r),
    .challenge b.who b.ctr (b.op + r)]

structure Valid (g : DAG) (c r : Nat) : Prop where
  late : c < b.op
  common : c ∈ b.prior
  past : ∀ j ≤ r, g.past (b.op + j) = b.snapshot j

theorem Valid.window {b : Row U} (p : b.Valid g c r) :
    Growing.Window g b.prior (b.snapshot r) b.op r :=
  ⟨rfl,fun j lt ↦ p.past j (Nat.le_of_lt lt)⟩

theorem Valid.keep {b : Row U} (p : b.Valid g c r) {g' : DAG}
    (stay : ∀ j ≤ r, g'.past (b.op + j) = g.past (b.op + j)) :
    b.Valid g' c r :=
  ⟨p.late,p.common,fun j le ↦ (stay j le).trans (p.past j le)⟩

theorem rotations (r : Nat) (x : U) (e : Nat) :
    Query.update x e ∈ b.entries r ↔ x = b.who ∧ e ∈ Finset.Ico b.op (b.op + (r+1)) := by
  have aux (u : U) (d : Nat) : Query.update x e ∈ turns u d r ↔ x = u ∧ d ≤ e ∧ e < d + r := by
    induction r generalizing d with
    | zero => simp [turns]
    | succ r ih =>
      rw [turns,List.mem_cons,Query.update.injEq,ih]
      grind
  rw [entries,List.mem_append,aux,Finset.mem_Ico]
  simp only [List.mem_cons,Query.update.injEq,reduceCtorEq,List.not_mem_nil,or_false,false_or]
  grind

end Row

variable [DecidableEq U] {I : Public.Inputs U P} {h z : Public.Group U P}
  {C : U → Nat} {used : Finset (U × Nat)}

def row (h : Public.Group U P) (C : U → Nat) (u : U) (r : Nat) : Row U :=
  ⟨u,h.rank,C u + r + 1,h.inbox u⟩

theorem count (I : Public.Inputs U P) (h : Public.Group U P) (u : U) (r : Nat) :
    (rotate I h u r).count u = h.count u + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [rotate,Round.post,Public.Group.count_new,ih,←Nat.add_assoc]

theorem other (I : Public.Inputs U P) (h : Public.Group U P) (r : Nat) (ne : x ≠ u) :
    (rotate I h u r).count x = h.count x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rotate,Round.post,other_count ne,ih]

theorem Ready.step (ok : Ready us c C h used) (mem : u ∈ us) (I : Public.Inputs U P) (r : Nat) :
    Ready us c (raise C u r) (rotate I h u (r+1)) (insert (u,C u+r+1) used) := by
  obtain ⟨w,steady⟩ := ok.fixed
  refine ⟨by rw [rotate.rank]; exact Nat.lt_of_lt_of_le ok.room (Nat.le_add_right _ _),
    ⟨w,rotate.fixed I steady mem _⟩,?_,?_,?_⟩
  · intro y hy
    by_cases eq : y = u
    · subst y
      rw [rotate.inbox]
      exact Finset.mem_union_left _ (ok.common _ mem)
    rw [rotate.other _ _ _ _ eq]
    exact ok.common _ hy
  · intro y
    by_cases eq : y = u
    · subst y
      rw [LocalCycles.count,ok.count,←Nat.add_assoc,raise,ite_eq_left rfl]
    rw [other _ _ _ eq,ok.count,raise,ite_eq_right eq]
  · intro y i hi
    rcases Finset.mem_insert.mp hi with eq | prior
    · rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
      simp [raise]
    have le := ok.asked _ _ prior
    unfold raise
    split
    · subst y; omega
    exact le

theorem runStep (I : Public.Inputs U P) (k r : Nat) (ok : Ready us c C h used)
    (mem : u ∈ us) :
    Run I k (some h,used) (steps u r ++ [.compromise u] ++ request u (C u + r + 1))
      (some (rotate I h u (r+1)),insert (u,C u+r+1) used) ((row h C u r).entries r) := by
  obtain ⟨w,steady⟩ := ok.fixed
  have turn := rotate.run I k used steady mem r
  let z := rotate I h u r
  have leak : Run I k (some z,used) [.compromise u] (some z,used) [.compromise u (z.inbox u)] :=
    ⟨rfl,rfl⟩
  have val : z.count u + 1 = C u + r + 1 := by rw [show z = rotate I h u r from rfl,count,ok.count]
  have ask := query I k used ((rotate.fixed I steady mem r).member mem) val (by
    intro before
    have := ok.asked _ _ before
    omega)
  have all := (turn.append leak).append ask
  simp only [z,rotate.inbox,rotate.rank,List.append_assoc,List.cons_append,List.nil_append] at all
  rw [List.append_assoc]; exact all

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
