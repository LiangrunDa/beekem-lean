module

public import Proofs.BeeKEM.Security.LiveWaveHeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

abbrev Response (U : Type) (P : Suite) (n : Nat) := Controller.Reply n (Reply U P)
abbrev Tail (U : Type) (P : Suite) (n : Nat) :=
  List (Response U P n) → Strategy U (Response U P n)

variable {U : Type} {P : Suite} {n k m : Nat}

def Allowed : Request U → Prop
  | .update .. | .remove .. | .deliver .. | .challenge .. | .reveal .. => True
  | _ => False

def Admissible : Strategy U (Response U P n) → Prop
  | .stop _ => True
  | .ask r next => Allowed r ∧ ∀ y, Admissible (next y)

def Policy (tail : Tail U P n) : Prop := ∀ hist, Admissible (tail hist)

variable [DecidableEq U] {v : View} {g : Public.Group U P} {s : Public.State U P}

structure Ready (v : View) (m : Nat) (g : Public.Group U P) : Prop where
  size : occupied (g.net.materialize v) = m + 1
  received : ∀ u, v ⊆ g.inbox u
  history : After g.net v g.seen

def Active (m : Nat) (s : Option (Public.Group U P)) : Prop :=
  ∃ g v, s = some g ∧ Ready v m g

namespace Ready

variable (h : Ready v m g)
include h

theorem depth (u : U) : (g.tree u).depth = Nat.clog 2 (m+2) := by
  have after : After g.net v (g.inbox u) := fun i hi ↦ h.history i (g.sub u hi)
  rw [Public.Group.tree, after.depth (h.received u), h.size]

theorem publish (u : U) (msg : Message U P) (ok : msg.added = none) :
    Ready v m (g.publish u msg) := by
  have stable := g.unchanged u msg
  have sub := (h.received u).trans (g.sub u)
  constructor
  · exact (congrArg occupied (stable.restrict sub).materialize).trans h.size
  · intro x
    change v ⊆ g.advance u x
    unfold Public.Group.advance
    split
    · exact (h.received x).trans (Finset.subset_insert _ _)
    · exact h.received x
  · intro i hi ne
    let N := g.network u msg
    change v ⊆ N.dag.past i ∧ (N.msg i).added = none
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have past : N.dag.past g.rank = g.inbox u := parents_new _ _ _
      have current : N.msg g.rank = msg := ite_eq_left rfl
      rw [current, past]
      exact ⟨h.received u, ok⟩
    · rw [stable.msg i hi, stable.past i hi]
      exact h.history i hi ne

theorem receive (x : U) (e : Nat) (he : e ∈ g.seen) : Ready v m (g.receive x e he) := by
  refine ⟨h.size, fun u ↦ ?_, h.history⟩
  change v ⊆ g.merge x e u
  unfold Public.Group.merge
  split
  · exact (h.received u).trans Finset.subset_union_left
  · exact h.received u

theorem deliver (u : U) (c : Nat) (x : U) : Active m (g.deliver u c x).state := by
  unfold Public.Group.deliver
  split
  · exact ⟨g, v, rfl, h⟩
  · split
    · split
      · rename_i i _ hi _
        exact ⟨_, v, rfl, h.receive x i hi⟩
      · exact ⟨g, v, rfl, h⟩
    · exact ⟨g, v, rfl, h⟩

end Ready

namespace Active

variable (h : Active m s.1) {r : Request U}
include h

theorem admits (ok : Allowed r) :
    Public.Admits (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) s.1 r := by
  obtain ⟨g, _, eq, ready⟩ := h
  rw [eq]
  cases r with
  | update u => exact fun _ ↦ ready.depth u
  | _ => first | contradiction | trivial

theorem step (I : Public.Inputs U P) (k : Nat) (ok : Allowed r) :
    Active m (I.plain k s r).state.1 := by
  cases r with
  | challenge | reveal => exact h
  | update u =>
    obtain ⟨g, v, eq, ready⟩ := h
    change Active m (I.process k s.1 (.update u)).state
    rw [eq, Public.Inputs.process]
    split
    · exact ⟨_, v, rfl, ready.publish u
        (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)) rfl⟩
    · exact ⟨g, v, rfl, ready⟩
  | remove u x =>
    obtain ⟨g, v, eq, ready⟩ := h
    change Active m (I.process k s.1 (.remove u x)).state
    rw [eq, Public.Inputs.process]
    split
    · exact ⟨_, v, rfl, ready.publish u (.remove x ((g.tree u).direct x)) rfl⟩
    · exact ⟨g, v, rfl, ready⟩
  | deliver u c x =>
    obtain ⟨g, v, eq, ready⟩ := h
    change Active m (I.process k s.1 (.deliver u c x)).state
    rw [eq]
    exact ready.deliver u c x
  | _ => contradiction

theorem follows (I : Public.Inputs U P) (k : Nat) {a : Strategy U (Response U P n)}
    (ok : Admissible a) :
    I.FollowsRoots k (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih => exact ⟨h.admits ok.1, fun y ↦ ih y (h.step I k ok.1) (ok.2 y)⟩

end Active
end Proofs.BeeKEM.Security.Live.Wave
