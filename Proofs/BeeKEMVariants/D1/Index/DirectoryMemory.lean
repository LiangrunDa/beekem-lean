module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryStable

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Tree

inductive Ref where
  | leaf (id : Nat)
  | node (id : Nat)

structure Row where
  test : Nat
  left : Ref
  right : Ref

abbrev Line := Nat × Row

def top : Tree → Ref
  | .tip e => .leaf e.id
  | .fork p _ _ _ => .node p.id

def nodes : Tree → List Line
  | .tip _ => []
  | .fork p i l r => (p.id,⟨i,l.top,r.top⟩) :: (l.nodes ++ r.nodes)

theorem node_count (t : Tree) : t.nodes.length = t.branches := by
  induction t with
  | tip => rfl
  | fork p i l r hl hr => rw [nodes,List.length_cons,List.length_append,hl,hr,branches]

def Clean (t : Tree) := (t.nodes.map Prod.fst).Nodup

variable {t u : Tree} {x p : Entry} {lo id d c : Nat}

theorem Good.branch (ok : Good lo t) (mem : id ∈ t.nodes.map Prod.fst) :
    ∃ e, t.Has e ∧ e.id = id := by
  induction ok with
  | tip => simp [nodes] at mem
  | @fork _ p i l r _ sample _ _ _ _ ihl ihr =>
    simp only [nodes,List.map_cons,List.map_append,List.mem_cons,List.mem_append] at mem
    rcases mem with eq | left | right
    · exact ⟨p,sample,eq.symm⟩
    · obtain ⟨e,h,eq⟩ := ihl left
      exact ⟨e,.inl h,eq⟩
    obtain ⟨e,h,eq⟩ := ihr right
    exact ⟨e,.inr h,eq⟩

theorem Graft.names (g : Graft x d t u c) :
    (u.nodes.map Prod.fst).Perm (x.id :: t.nodes.map Prod.fst) := by
  induction g with
  | here =>
    unfold splitAt
    split <;> simp [nodes]
  | left _ ih =>
    simp only [nodes,List.map_cons,List.map_append]
    exact (List.Perm.cons _ (ih.append_right _)).trans (List.Perm.swap ..)
  | right _ ih =>
    simp only [nodes,List.map_cons,List.map_append]
    exact (List.Perm.cons _ ((ih.append_left _).trans List.perm_middle)).trans
      (List.Perm.swap ..)

theorem Graft.clean (g : Graft x d t u c) (prior : Clean t) (fresh : x.id ∉ t.nodes.map Prod.fst) :
    Clean u := g.names.symm.nodup (List.nodup_cons.mpr ⟨fresh,prior⟩)

def Stored (mem : Nat → Row) (t : Tree) : Prop := ∀ w ∈ t.nodes, mem w.1 = w.2

def writes (mem : Nat → Row) : List Line → Nat → Row
  | [] => mem
  | (i,row) :: tail => Function.update (writes mem tail) i row

structure Covers (t u : Tree) (work : List Line) : Prop where
  included : ∀ w ∈ work, w ∈ u.nodes
  fixes : ∀ w ∈ u.nodes, w ∈ work ∨ w ∈ t.nodes

theorem Covers.sound {work : List Line} {mem : Nat → Row} (plan : Covers t u work)
    (ok : Clean u) (old : Stored mem t) : Stored (writes mem work) u := by
  have go (ws : List Line) (incl : ∀ w ∈ ws, w ∈ u.nodes)
      (w : Line) (present : w ∈ u.nodes) (source : w ∈ ws ∨ w ∈ t.nodes) :
      writes mem ws w.1 = w.2 := by
    induction ws with
    | nil =>
      exact old w (source.resolve_left (List.not_mem_nil))
    | cons a ws ih =>
      obtain ⟨k,node⟩ := a
      rw [writes]
      by_cases eq : w.1 = k
      · have ident := List.inj_on_of_nodup_map ok present
          (incl _ (List.mem_cons_self ..)) eq
        rw [ident]
        exact Function.update_self ..
      rw [Function.update_of_ne eq]
      refine ih (fun z hz ↦ incl z (List.mem_cons_of_mem _ hz)) ?_
      exact source.imp_left fun h ↦
        (List.mem_cons.mp h).resolve_left (fun same ↦ eq (congrArg Prod.fst same))
  exact fun w hw ↦ go work plan.included w hw (plan.fixes w hw)

theorem writes_skip (mem : Nat → Row) (ws : List Line) (id : Nat)
    (old : id ∉ ws.map Prod.fst) : writes mem ws id = mem id := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    obtain ⟨i,cell⟩ := a
    rw [List.map_cons,List.mem_cons,not_or] at old
    rw [writes,Function.update_of_ne old.1,ih old.2]

end BeeKEMVariants.Dynamic.Directory.Tree
