import Proofs.BeeKEM.Security.LiveWaveReturn
import Proofs.BeeKEM.Security.WideCorrectPeers

namespace Proofs.BeeKEM.Security.Live.Public.Group.TerminalHelper

variable {U : Type} {P : Suite} [DecidableEq U]
  (g : Group U P) {x y : U} (p : P.PK)

theorem no_key {v : View} {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
    (closed : N.dag.Closed v) (honest : N.Honest K ops v)
    (other : y ≠ N.creator)
    (fresh : ∀ i ∈ v, ∀ w, (N.msg i).fresh ≠ some (y,w)) :
    (N.materialize v).key y = none := by
  cases h : (N.materialize v).key y with
  | none => rfl
  | some w =>
    rcases Network.key_origin closed honest (n := 0) (.inl rfl) h with
      ⟨_, same, _⟩ | ⟨i, hi, _, now⟩
    · exact (other same).elim
    · exact (fresh i hi w now).elim

theorem new_invitation (ne : y ≠ x) (empty : g.inbox y = ∅)
    (absent : (g.tree x).key y = none)
    (prior : ∀ j ∈ g.inbox x, (g.net.materialize (g.net.dag.atEvent j)).key y = none) :
    let h := g.publish x (.add y p)
    h.ready y g.rank = true ∧ h.merge y g.rank y = h.inbox x ∧
      (h.tree x).key y = some p ∧ (h.tree x).key x = (g.tree x).key x := by
  let h := g.publish x (.add y p)
  have past : h.net.dag.past g.rank = g.inbox x := parents_new _ _ _
  have unchanged : Unchanged g.net h.net g.seen := g.unchanged x _
  have view : h.inbox y = ∅ :=
    (show h.inbox y = g.inbox y from ite_eq_right ne).trans empty
  have inv : h.invited y g.rank = true := by
    have msg : h.net.msg g.rank = .add y p := ite_eq_left rfl
    rw [invited, msg, Bool.and_eq_true]
    refine ⟨decide_eq_true rfl, decide_eq_true ?_⟩
    intro i hi present
    rw [past] at hi
    have seen := g.sub x hi
    have eq : h.net.dag.atEvent i = g.net.dag.atEvent i :=
      congrArg (insert i) (unchanged.past _ seen)
    rw [eq, (unchanged.restrict (g.net.dag.event_subset g.closed seen)).materialize,
      prior i hi] at present
    contradiction
  have merged : h.merge y g.rank y = h.inbox x := by
    rw [merge, ite_eq_left rfl, view, Finset.empty_union]
    exact g.own_event _ _
  have new : (h.tree x).key y = some p := by
    rw [show h = _ from rfl, own_new, Message.apply, Tree.key_add _ _ _ _ absent,
      ite_eq_left rfl]
  have old : (h.tree x).key x = (g.tree x).key x := by
    rw [show h = _ from rfl, own_new, Message.apply, Tree.key_add _ _ _ _ absent,
      ite_eq_right ne.symm]
  refine ⟨?_, merged, new, old⟩
  change h.ready y g.rank = true
  rw [ready, merged, view, inv, show (h.net.materialize (h.inbox x)).key y = _ from new]
  simp

theorem return_update (ne : x ≠ y) (sync : g.inbox x = g.inbox y)
    (present : ((g.tree y).key x).isSome = true) (m : Patch P) (u : List P.PK) :
    let h := g.publish y (.update y m u)
    h.ready x g.rank = true ∧ h.merge x g.rank x = h.net.dag.atEvent g.rank := by
  let h := g.publish y (.update y m u)
  have past : h.net.dag.past g.rank = g.inbox y := parents_new _ _ _
  have view : h.inbox x = g.inbox y :=
    (show h.inbox x = g.inbox x from ite_eq_right ne).trans sync
  have merged : h.merge x g.rank x = h.net.dag.atEvent g.rank := by
    rw [merge, ite_eq_left rfl, view, Finset.union_eq_right.mpr]
    rw [DAG.atEvent, past]
    exact Finset.subset_insert _ _
  have key : ((h.net.materialize (h.net.dag.atEvent g.rank)).key x).isSome = true := by
    rw [show h.net.dag.atEvent g.rank = h.inbox y from g.own_event _ _]
    change ((h.tree y).key x).isSome = true
    rw [show h = _ from rfl, own_new, Message.apply, Tree.key_install,
      ite_eq_right (fun both ↦ ne both.1)]
    exact present
  have fresh : g.rank ∉ g.inbox y := fun h ↦ nextId_fresh _ (g.sub y h)
  refine ⟨?_,merged⟩
  change h.ready x g.rank = true
  rw [ready, merged, key, view, past]
  simp [fresh]

theorem joined_return (ne : y ≠ x) (empty : g.inbox y = ∅)
    (absent : (g.tree x).key y = none) (prior : ∀ j ∈ g.inbox x,
      (g.net.materialize (g.net.dag.atEvent j)).key y = none)
    (present : ((g.tree x).key x).isSome = true) :
    let h := g.publish x (.add y p)
    let j := h.receive y g.rank (Finset.mem_insert_self _ _)
    h.ready y g.rank = true ∧ j.inbox x = j.inbox y ∧ (j.tree y).key y = some p ∧
      ∀ (m : Patch P) (u : List P.PK),
        let t := j.publish y (.update y m u)
        t.ready x j.rank = true ∧ t.merge x j.rank x = t.net.dag.atEvent j.rank := by
  let h := g.publish x (.add y p)
  let j := h.receive y g.rank (Finset.mem_insert_self _ _)
  obtain ⟨rd, merged, ky, kx⟩ := new_invitation g p ne empty absent prior
  have src : j.inbox x = h.inbox x := ite_eq_right ne.symm
  have dst : j.inbox y = h.inbox x := merged
  have sync := src.trans dst.symm
  have same : j.tree y = h.tree x := by
    change h.net.materialize (j.inbox y) = _
    rw [dst]
    rfl
  refine ⟨rd, sync, ?_, fun m u ↦ return_update j ne.symm sync ?_ m u⟩
  · change (j.tree y).key y = _
    rw [same]
    exact ky
  · rw [same]
    exact (congrArg Option.isSome kx).trans present

#print axioms no_key
#print axioms new_invitation
#print axioms return_update
#print axioms joined_return

end Proofs.BeeKEM.Security.Live.Public.Group.TerminalHelper
