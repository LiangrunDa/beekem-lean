module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryMemory

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Tree

structure Plan where
  head : Ref
  moved : Bool
  ops : List Line
  steps : Nat

def start (x : Entry) (d : Nat) (old : Ref) : Plan :=
  let kids := if bit x.key d then (old,Ref.leaf x.id) else (.leaf x.id,old)
  ⟨.node x.id,true,[(x.id,⟨d,kids.1,kids.2⟩)],1⟩

def Plan.up (a : Plan) (slot i : Nat) (l r : Ref) : Plan :=
  let ops := if a.moved then (slot,⟨i,l,r⟩) :: a.ops else a.ops
  ⟨.node slot,false,ops,a.steps+1⟩

def patch (x : Entry) (d : Nat) : Tree → Plan
  | .tip e => start x d (.leaf e.id)
  | .fork p i l r =>
    if i < d then
      if bit x.key i then
        let down := patch x d r
        down.up p.id i l.top down.head
      else
        let down := patch x d l
        down.up p.id i down.head r.top
    else start x d (.node p.id)

structure Applied (t u : Tree) (a : Plan) : Prop where
  head : a.head = u.top
  prior : a.moved = false → u.top = t.top
  rows : Covers t u a.ops
  small : a.ops.length + (if a.moved then 1 else 0) ≤ 2

variable {l l' r r' t u : Tree} {a : Plan}

theorem start_spec (x : Entry) (d : Nat) (t : Tree) :
    Applied t (splitAt x d t) (start x d t.top) := by
  cases key : bit x.key d <;> simp only [splitAt,start,key,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    refine ⟨rfl,fun h ↦ by contradiction,⟨?_,?_⟩,le_rfl⟩
    · simp [nodes,top]
    intro w hw
    simpa [nodes,top] using hw

theorem Plan.size_up (a : Plan) (slot i : Nat) (l r : Ref)
    (bound : a.ops.length + (if a.moved then 1 else 0) ≤ 2) :
    (a.up slot i l r).ops.length + (if (a.up slot i l r).moved then 1 else 0) ≤ 2 := by
  simp only [up,Bool.false_eq_true,ite_false,Nat.add_zero]
  cases flag : a.moved <;>
    simp only [flag,ite_true,Bool.false_eq_true,ite_false,List.length_cons,Nat.add_zero] at bound ⊢ <;>
    exact bound

theorem Applied.left (h : Applied l l' a) (p : Entry) (i : Nat) (r : Tree) :
    Applied (.fork p i l r) (.fork p i l' r) (a.up p.id i a.head r.top) := by
  refine ⟨rfl,fun _ ↦ rfl,⟨?_,?_⟩,Plan.size_up _ _ _ _ _ h.small⟩
  · intro w hw
    simp only [Plan.up,h.head] at hw
    rw [nodes,List.mem_cons,List.mem_append]
    split at hw
    · exact (List.mem_cons.mp hw).imp_right fun got ↦ .inl (h.rows.included w got)
    exact .inr (.inl (h.rows.included w hw))
  intro w hw
  simp only [nodes,List.mem_cons,List.mem_append] at hw ⊢
  rcases hw with eq | sub | same
  · cases flag : a.moved
    · exact .inr (.inl (by rw [eq,h.prior flag]))
    · exact .inl (by simp only [Plan.up,flag,ite_true,h.head,List.mem_cons]; exact .inl eq)
  · rcases h.rows.fixes w sub with change | reuse
    · exact .inl (by simp only [Plan.up]; split <;> first | exact change | exact List.mem_cons_of_mem _ change)
    exact .inr (.inr (.inl reuse))
  exact .inr (.inr (.inr same))

theorem Applied.right (h : Applied r r' a) (p : Entry) (i : Nat) (l : Tree) :
    Applied (.fork p i l r) (.fork p i l r') (a.up p.id i l.top a.head) := by
  refine ⟨rfl,fun _ ↦ rfl,⟨?_,?_⟩,Plan.size_up _ _ _ _ _ h.small⟩
  · intro w hw
    simp only [Plan.up,h.head] at hw
    rw [nodes,List.mem_cons,List.mem_append]
    split at hw
    · exact (List.mem_cons.mp hw).imp_right fun got ↦ .inr (h.rows.included w got)
    exact .inr (.inr (h.rows.included w hw))
  intro w hw
  simp only [nodes,List.mem_cons,List.mem_append] at hw ⊢
  rcases hw with eq | same | sub
  · cases flag : a.moved
    · exact .inr (.inl (by rw [eq,h.prior flag]))
    · exact .inl (by simp only [Plan.up,flag,ite_true,h.head,List.mem_cons]; exact .inl eq)
  · exact .inr (.inr (.inl same))
  rcases h.rows.fixes w sub with change | reuse
  · exact .inl (by simp only [Plan.up]; split <;> first | exact change | exact List.mem_cons_of_mem _ change)
  exact .inr (.inr (.inr reuse))

theorem patch_spec (x : Entry) (d : Nat) (t : Tree) :
    Applied t (place x d t).1 (patch x d t) ∧ (patch x d t).steps = (place x d t).2 := by
  induction t with
  | tip e => exact ⟨start_spec _ _ _,rfl⟩
  | fork p i l r hl hr =>
    rw [patch,place]
    split
    · split
      · exact ⟨hr.1.right p i l,congrArg (·+1) hr.2⟩
      exact ⟨hl.1.left p i r,congrArg (·+1) hl.2⟩
    exact ⟨start_spec _ _ _,rfl⟩

theorem patch_charges {lo d : Nat} (ok : Good lo t) (x : Entry) (base : lo ≤ d) :
    (patch x d t).ops.length ≤ 2 ∧ (patch x d t).steps + lo ≤ d + 1 := by
  obtain ⟨spec,cost⟩ := patch_spec x d t
  exact ⟨(Nat.le_add_right _ _).trans spec.small,by rw [cost]; exact place_cost ok x base⟩

end BeeKEMVariants.Dynamic.Directory.Tree
