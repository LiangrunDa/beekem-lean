module

public import Proofs.BeeKEM.Security.LiveSeriesHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite}

def Generated (I : Public.Inputs Bool P) (leaf : Bool → Nat → P.PK) : Prop :=
  ∀ u i t, (I.patch u i t).personal = leaf u i

structure Ready (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK)
    (g : Public.Group Bool P) : Prop where
  ledger : Ledger initial leaf g.net g.seen
  received : ∀ u, 1 ∈ g.inbox u

def Active (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK)
    (s : Option (Public.Group Bool P)) : Prop :=
  ∃ g, s = some g ∧ Ready initial leaf g

def Allowed : Request Bool → Prop
  | .update .. | .deliver .. | .challenge .. | .reveal .. => True
  | _ => False

variable {initial : Bool → P.PK} {leaf : Bool → Nat → P.PK}
  {g : Public.Group Bool P} {I : Public.Inputs Bool P}

theorem joined (I : Public.Inputs Bool P) (leaf : Bool → Nat → P.PK) :
    Ready I.initial leaf (Pair.joined I) := by
  constructor
  · refine ⟨rfl, rfl, Pair.invite_mem I, rfl, rfl, ?_⟩
    intro i hi ne
    exact False.elim (ne (Finset.mem_singleton.mp hi))
  · intro u
    cases u
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

namespace Ready

variable (h : Ready initial leaf g)
include h

theorem local_view (u : Bool) :
    Labeled (Source initial leaf g.net (g.inbox u)) (g.tree u) :=
  (h.ledger.restrict (g.sub u) (h.received u)).materialize

theorem rank : 2 ≤ g.rank := lt_nextId h.ledger.invited

theorem root (u : Bool) : roots initial leaf ⟨u, g.rank, g.tree u⟩ := by
  have view := h.local_view u
  obtain ⟨q, peer⟩ := view.shape.member (!u)
  exact ⟨h.rank, view.shape, q, peer,
    (view.labels _ _ peer).known (fun _ hj ↦ lt_nextId (g.sub _ hj))⟩

theorem publish (u : Bool) (path : Patch P) (ds : List P.PK)
    (new : path.personal = leaf u g.rank) :
    Ready initial leaf (g.publish u (.update u path ds)) := by
  let msg := Message.update u path ds
  let N := g.network u msg
  have stable := g.unchanged u msg
  have first := h.ledger.invited
  constructor
  · refine ⟨h.ledger.creator, h.ledger.firstKey, Finset.mem_insert_of_mem first,
      (stable.past 1 first).trans h.ledger.first,
      (stable.msg 1 first).trans h.ledger.invitation, ?_⟩
    intro i hi ne
    change 1 ∈ N.dag.past i ∧ ∃ u path old, N.msg i = .update u path old ∧
      path.personal = leaf u i
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have past : N.dag.past g.rank = g.inbox u := parents_new _ _ _
      have current : N.msg g.rank = msg := ite_eq_left rfl
      exact ⟨past.symm ▸ h.received u, u, path, ds, current, new⟩
    · rw [stable.past i hi, stable.msg i hi]
      exact h.ledger.updates i hi ne
  · intro x
    change 1 ∈ g.advance u x
    unfold Public.Group.advance
    split
    · exact Finset.mem_insert_of_mem (h.received x)
    · exact h.received x

theorem receive (x : Bool) (i : Nat) (hi : i ∈ g.seen) :
    Ready initial leaf (g.receive x i hi) := by
  refine ⟨h.ledger, ?_⟩
  intro u
  change 1 ∈ g.merge x i u
  unfold Public.Group.merge
  split
  · exact Finset.mem_union_left _ (h.received u)
  · exact h.received u

theorem deliver (u : Bool) (c : Nat) (x : Bool) :
    Active initial leaf (g.deliver u c x).state := by
  unfold Public.Group.deliver
  split
  · exact ⟨g, rfl, h⟩
  · split
    · split
      · rename_i i _ hi _
        exact ⟨_, rfl, h.receive x i hi⟩
      · exact ⟨g, rfl, h⟩
    · exact ⟨g, rfl, h⟩

end Ready

namespace Active

variable {s : Public.State Bool P} {r : Request Bool}

theorem admits (h : Active initial leaf s.1) (ok : Allowed r) :
    Public.Admits (roots initial leaf) s.1 r := by
  obtain ⟨g, present, ready⟩ := h
  rw [present]
  cases r with
  | update u => exact fun _ ↦ ready.root u
  | _ => first | contradiction | trivial

theorem step (fresh : Generated I leaf) (k : Nat)
    (h : Active I.initial leaf s.1) (ok : Allowed r) :
    Active I.initial leaf (I.plain k s r).state.1 := by
  cases r with
  | challenge | reveal => exact h
  | deliver u c x =>
    obtain ⟨g, present, ready⟩ := h
    change Active _ _ (I.process k s.1 (.deliver u c x)).state
    rw [present]
    exact ready.deliver u c x
  | update u =>
    obtain ⟨g, present, ready⟩ := h
    change Active _ _ (I.process k s.1 (.update u)).state
    rw [present, Public.Inputs.process]
    split
    · exact ⟨_, rfl, ready.publish u _ _ (fresh u g.rank (g.tree u))⟩
    · exact ⟨g, rfl, ready⟩
  | _ => contradiction

end Active
end Proofs.BeeKEM.Security.Live.Series
