module

public import Proofs.BeeKEM.Security.LiveRejoinCycles

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave

variable {U : Type} {P : Suite}

variable [DecidableEq U] {s v : View} {e : Nat}

structure Active (v : View) (users : List U) (g : Public.Group U P) : Prop where
  base : v ⊆ g.seen
  later : Later g.net v g.seen
  memberAt : ∀ x ∈ users, (g.net.materialize v).Member x
  received : ∀ x ∈ users, v ⊆ g.inbox x

namespace Active

variable {g : Public.Group U P} {users : List U} (h : Active v users g)
include h

theorem active {x : U} (hx : x ∈ users) (lo : v ⊆ s) (hi : s ⊆ g.seen) :
    (g.net.materialize s).Member x :=
  Later.member (fun _ he ↦ h.later _ (hi he)) lo (h.memberAt x hx)

theorem member {x : U} (hx : x ∈ users) : (g.tree x).Member x :=
  h.active hx (h.received x hx) (g.sub x)

theorem post (I : Public.Inputs U P) {u : U} (hu : u ∈ users) :
    Active v users (Round.post I g u) := by
  let m := Round.message I g u
  have stable := (g.unchanged u m).restrict h.base
  have same : (Round.post I g u).net.materialize v = g.net.materialize v := stable.materialize
  refine ⟨h.base.trans (Finset.subset_insert _ _), ?_, by rw [same]; exact h.memberAt,
    ?_⟩
  · intro e he out
    rcases Finset.mem_insert.mp he with rfl | he
    · have now : (Round.post I g u).net.msg g.rank = m := ite_eq_left rfl
      have past : (Round.post I g u).net.dag.past g.rank = g.inbox u := parents_new _ _ _
      rw [past, Network.isUpdate, now]
      exact ⟨h.received u hu, rfl⟩
    · have old := g.unchanged u m
      change v ⊆ (g.network u m).dag.past e ∧ (g.network u m).isUpdate e = true
      rw [old.past _ he, Network.isUpdate, old.msg _ he]
      exact h.later e he out
  · intro x hx
    change v ⊆ g.advance u x
    rw [Public.Group.advance]
    split
    · exact (h.received x hx).trans (Finset.subset_insert _ _)
    · exact h.received _ hx

theorem spread {e : Nat} (seen : e ∈ g.seen) (ys : List U) :
    Active v users (Growing.spread g e seen ys) := by
  constructor
  · rw [Growing.spread.seen]
    exact h.base
  · rw [Growing.spread.net, Growing.spread.seen]
    exact h.later
  · rw [Growing.spread.net]
    exact h.memberAt
  · intro x hx
    rw [Growing.spread.inbox]
    split
    · exact (h.received x hx).trans Finset.subset_union_left
    · exact h.received x hx

theorem ready {x : U} (hx : x ∈ users) {e : Nat} (seen : e ∈ g.seen)
    (past : g.net.dag.past e = v) (fresh : e ∉ g.inbox x) : g.ready x e = true := by
  have mem := h.active hx ((h.received x hx).trans Finset.subset_union_left)
    (Finset.union_subset (g.sub x) (g.net.dag.event_subset g.closed seen))
  rw [Public.Group.ready, Public.Group.merge, ite_eq_left rfl, past, decide_eq_true fresh,
    decide_eq_true (h.received x hx), Option.isSome_iff_exists.mpr mem]
  rfl

omit h

variable (I : Public.Inputs U P) {xs : List U} {u : U}

theorem rotated (h : Active v xs g) (mem : u ∈ xs) (r : Nat) : Active v xs (rotate I g u r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.post I mem

theorem rotations (k : Nat) (used : Finset (U × Nat)) (h : Active v xs g) (mem : u ∈ xs) (r : Nat) :
    Run I k (some g, used) (steps u r) (some (rotate I g u r), used) (turns u g.rank r) := by
  induction r generalizing g with
  | zero => exact Run.nil _ _ _
  | succ r ih =>
    have tail := ih (h.post I mem)
    have next : (Round.post I g u).rank = g.rank+1 := nextId_insert _
    rw [next] at tail
    rw [steps, List.replicate_succ, turns, rotate.cons]
    exact (update I k used (h.member mem)).append tail

end Active

variable {a b : U} {g : Public.Group U P} {users : List U}

theorem Duo.active (h : Duo a b g) : Active g.seen [a, b] g := by
  refine ⟨Finset.Subset.refl _, fun _ he out ↦ (out he).elim, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.creator
    · exact h.peer
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.mine.symm.subset
    · exact h.other.symm.subset

structure Parallel (users : List U) (v : View) (e : Nat) (g : Public.Group U P) : Prop
    extends Active v users g where
  prior : e ∉ v
  outside : e+1 ∉ v
  left : g.net.dag.past e = v
  right : g.net.dag.past (e+1) = v
  whole : g.seen = insert (e+1) (insert e v)
  next : g.rank = e+2

namespace Parallel

variable (h : Parallel users v e g)
include h

theorem firstMem : e ∈ g.seen := by rw [h.whole]; simp

theorem secondMem : e+1 ∈ g.seen := by rw [h.whole]; simp

theorem concurrent : Concurrent g.net.dag e (e+1) := by
  rw [Concurrent, h.left, h.right]
  exact ⟨by omega, h.prior, h.outside⟩

theorem spread {i : Nat} (seen : i ∈ g.seen) (xs : List U) :
    Parallel users v e (Growing.spread g i seen xs) := by
  refine ⟨h.toActive.spread seen xs, h.prior, h.outside, ?_, ?_,
    (Growing.spread.seen seen xs).trans h.whole, (Growing.spread.rank seen xs).trans h.next⟩
  · rw [Growing.spread.net, h.left]
  · rw [Growing.spread.net, h.right]

end Parallel

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
