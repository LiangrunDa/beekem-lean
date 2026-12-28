module

public import Proofs.BeeKEMVariants.D1.Machine.PoolAccess

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M n peak budget : ℕ} {g h : Variants.C1.History (Fin M)} {s t : View}
    {f f' : RosterTree.Generation (Key M)} {p : Table M} {m : Memory M}
    {e : Edit M} {old new : RosterTree.Tree (Key M)}

inductive Changes (M : ℕ) where
  | skip
  | node (left : Changes M) (e : Row M) (right : Changes M)

namespace Changes

def list : Changes M → List (Row M)
  | .skip => []
  | .node l e r => l.list ++ e :: r.list

def emit : Changes M → List (Row M) → List (Row M) × ℕ
  | .skip, xs => (xs,1)
  | .node l e r, xs =>
    let b := emit r xs
    let a := emit l (e :: b.1)
    (a.1,a.2 + b.2 + 1)

theorem emit_spec (d : Changes M) (xs : List (Row M)) :
    emit d xs = (d.list ++ xs, 2 * d.list.length + 1) := by
  induction d generalizing xs with
  | skip => rfl
  | node l e r hl hr =>
    simp only [emit,hr,hl,list,List.append_assoc,List.cons_append,List.length_append,List.length_cons,
      Prod.mk.injEq,true_and]
    omega

def all : RosterTree.Tree (Key M) → Changes M
  | .leaf => .skip
  | .inner n k _ l r => .node (all l) (row n k l r) (all r)

theorem all_list (b : RosterTree.Tree (Key M)) : (all b).list = layout b := by
  induction b with
  | leaf => rfl
  | inner n k v l r hl hr => rw [all,list,hl,hr,layout]

end Changes

theorem old_subset (tree : RosterTree.Old old new) : layout new ⊆ layout old := by
  induction tree with
  | root => exact List.Subset.refl _
  | left _ ih =>
    intro e h
    apply ih
    rw [layout]
    exact List.mem_append_left _ h
  | right _ ih =>
    intro e h
    apply ih
    rw [layout]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

structure Delta (old new : RosterTree.Tree (Key M)) (d : Changes M) (b : ℕ) : Prop where
  size : d.list.length ≤ b
  sub : d.list ⊆ layout new
  cover : ∀ e ∈ layout new, e ∈ d.list ∨ e ∈ layout old

theorem delta_exists (copy : RosterTree.Copy old new budget) :
    ∃ d, Delta old new d budget := by
  induction copy with
  | nil => exact ⟨.skip,Nat.zero_le _,List.Subset.refl _,fun _ h ↦ Or.inl h⟩
  | reuse same =>
    exact ⟨.skip,Nat.zero_le _,List.nil_subset _,fun _ h ↦ Or.inr (old_subset same h)⟩
  | @node n k v l r a b c _ _ cap ihl ihr =>
    obtain ⟨x,hx⟩ := ihl
    obtain ⟨y,hy⟩ := ihr
    refine ⟨.node x (row n k l r) y,?_,?_,?_⟩
    · have := hx.size
      have := hy.size
      rw [Changes.list,List.length_append,List.length_cons]
      omega
    · intro e he
      simp only [Changes.list,layout,List.mem_append,List.mem_cons] at he ⊢
      exact he.imp (fun h ↦ hx.sub h) (fun h ↦ h.imp_right (fun m ↦ hy.sub m))
    · intro e he
      simp only [Changes.list,layout,List.mem_append,List.mem_cons] at he ⊢
      rcases he with left | same | right
      · exact (hx.cover _ left).imp_left Or.inl
      · exact Or.inl (Or.inr (Or.inl same))
      · exact (hy.cover _ right).imp_left fun h ↦ Or.inr (Or.inr h)

theorem Delta.write {d : Changes M} {peak' : ℕ}
    (change : Delta f.root f'.root d budget)
    (before : Linked p f g s peak) (data : Holds p m f.root)
    (safe : Edit.Compatible (read p) e) (after : Linked (revise p e) f' h t peak') :
    Holds (revise p e) (patch (revise p e) m d.list) f'.root ∧
    Writes (revise p e) d.list m (patch (revise p e) m d.list)
      (2*d.list.length) d.list.length := by
  refine ⟨after.patch_correct change.sub ?_,after.patch_cost change.sub m⟩
  intro z hz
  rcases change.cover z hz with update | unchanged
  · exact Or.inl update
  obtain ⟨i,old⟩ := before.present unchanged
  obtain ⟨j,new⟩ := after.present hz
  have same := revise_keeps before.past.exact.1 safe old new
  subst j
  right
  rw [peek,new,← old]
  exact data _ unchanged

theorem Linked.rebuild_fields (link : Linked p f g s peak) (m : Memory M) :
    let xs := ((Changes.all f.root).emit []).1
    xs.length = (Roster.roster g s).card ∧
    Holds p (patch p m xs) f.root ∧
    Writes p xs m (patch p m xs) (2*xs.length) xs.length := by
  rw [Changes.emit_spec,Changes.all_list,List.append_nil]
  dsimp only
  refine ⟨?_,link.patch_correct (List.Subset.refl _) (fun _ h ↦ Or.inl h),
    link.patch_cost (List.Subset.refl _) m⟩
  rw [← List.length_map (f := Prod.fst),layout_keys,List.length_map,link.tree.listed,length_rows]

def fieldBudget (before after : ℕ) (extra : Bool) :=
  if extra then after else 3 * RosterTree.levels before

structure Written (p : Table M) (m : Memory M) (tree : RosterTree.Tree (Key M))
    (d : Changes M) (limit : ℕ) : Prop where
  size : (d.emit []).1.length ≤ limit
  steps : (d.emit []).2 ≤ 2*limit+1
  nodes : Holds p (patch p m (d.emit []).1) tree
  safe : Writes p (d.emit []).1 m (patch p m (d.emit []).1)
    (2*(d.emit []).1.length) (d.emit []).1.length

theorem Linked.commit_fields {idx : Range.Index} {a : Item M}
    (before : Linked p f g s peak) (data : Holds p m f.root)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (result : HotRoster.Result g s idx a h t) :
    let out := RosterTree.run f idx (read p) (drops g s) a
    let ed := plan idx (read p) (drops g s) a
    let table := take p ed out.emitted
    let extra := RosterTree.rebuildFor idx a
    let prev := (Roster.roster g s).card
    let now := (Roster.roster h t).card
    Linked table out.live h t (max peak now) ∧
      Runs (takeCode ed out.emitted) p table () (reads now extra) (writes now extra) ∧
      out.frames ≤ RosterTree.budget prev now extra ∧
      ∃ d, Written table m out.live.root d (fieldBudget prev now extra) := by
  obtain ⟨after,charge,work⟩ := before.next rep result
  dsimp only
  refine ⟨after,charge,work,?_⟩
  let out := RosterTree.run f idx (read p) (drops g s) a
  let ed := plan idx (read p) (drops g s) a
  cases extra : RosterTree.rebuildFor idx a with
  | true =>
    refine ⟨Changes.all out.live.root,?_⟩
    obtain ⟨sz,ok,runs⟩ := after.rebuild_fields m
    refine ⟨sz.le,?_,ok,runs⟩
    simp only [Changes.emit_spec,List.append_nil] at sz
    rw [Changes.emit_spec]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 sz.le)
  | false =>
    have ord : RosterTree.run f idx (read p) (drops g s) a = RosterTree.revise f ed := by
      unfold RosterTree.run RosterTree.changeRoster
      exact ite_eq_right (Bool.eq_false_iff.mp extra)
    have act : Edit.Valid (RosterTree.keys f.root) ed := by
      have hva := plan_valid rep a
      have full : kept idx (rows g s) a = (rows g s,0) := by
        rw [kept,cut]
        exact ite_eq_right (Bool.eq_false_iff.mp extra)
      rw [full] at hva
      rw [before.tree.listed]
      unfold ed
      rw [before.same]
      exact hva
    obtain ⟨d,change⟩ := delta_exists (RosterTree.single_persistent before.tree.valid act).1
    rw [ord] at after ⊢
    have delta : Delta f.root (RosterTree.revise f ed).live.root d
        (3 * RosterTree.levels f.root.size) := change
    obtain ⟨ok,runs⟩ := delta.write before data (compatible idx (read p) (drops g s) a) after
    refine ⟨d,?_⟩
    have le := delta.size
    rw [before.tree.count] at le
    constructor
    · rw [Changes.emit_spec,List.append_nil]
      exact le
    · rw [Changes.emit_spec]
      exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 le)
    · rw [Changes.emit_spec,List.append_nil]
      exact ok
    · rw [Changes.emit_spec,List.append_nil]
      exact runs

end BeeKEMVariants.Dynamic.D1Pool
