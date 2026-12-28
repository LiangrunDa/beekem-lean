module

public import Proofs.BeeKEM.Security.LiveWaveStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U : Type} {P : Suite} [DecidableEq U]

namespace Public.Group

variable (g : Group U P) (u : U) (msg : Message U P)

theorem sent_new : (g.publish u msg).sent u = g.sent u ++ [g.rank] := by
  let old := g.seen.filter fun i ↦ g.author i = u
  have eq : (g.publish u msg).seen.filter (fun i ↦ (g.publish u msg).author i = u) =
      insert g.rank old := by
    ext i
    change i ∈ ((insert g.rank g.seen).filter fun i ↦
      (if i = g.rank then u else g.author i) = u) ↔ _
    by_cases h : i = g.rank <;> simp [h, old]
  have later : ∀ i ∈ old, g.rank ≥ i :=
    fun _ hi ↦ (lt_nextId (Finset.mem_filter.mp hi).1).le
  have fresh : g.rank ∉ old := fun hi ↦ nextId_fresh _ (Finset.mem_filter.mp hi).1
  rw [sent, eq, Finset.sort_insert _ later fresh, List.reverse_cons]
  rfl

theorem count_new : (g.publish u msg).count u = g.count u + 1 := by
  simp only [count, sent_new, List.length_append, List.length_singleton, ← Nat.add_assoc]
  rfl

theorem index_new : (g.publish u msg).index u (g.count u + 1) = some g.rank := by
  rw [index, sent_new]
  change (if g.base u < g.count u + 1 then
    (g.sent u ++ [g.rank])[g.count u + 1 - g.base u - 1]? else none) = _
  have sub : g.count u + 1 - g.base u - 1 = (g.sent u).length := by unfold count; omega
  rw [ite_eq_left (by unfold count; omega), sub, List.getElem?_append_right le_rfl]
  simp

end Public.Group

namespace Wave

structure Roster (a : U) (xs : List U) (g : Public.Group U P) : Prop where
  count : g.count a = xs.length + 1
  size : occupied (g.net.materialize g.seen) = xs.length + 1
  members : ∀ u, (g.net.materialize g.seen).Member u ↔ u ∈ a :: xs
  absent : ∀ u, u ∉ a :: xs → ∀ j ∈ g.seen,
    (g.net.materialize (g.net.dag.atEvent j)).key u = none

structure Joined (a : U) (xs : List U) (g : Public.Group U P) extends Roster a xs g where
  sync : ∀ u ∈ a :: xs, g.inbox u = g.seen

structure Pending (a : U) (xs : List U) (x : U) (i : Nat) (g : Public.Group U P) : Prop
    extends Roster a (x :: xs) g where
  pos : i ∈ g.seen
  last : g.net.dag.atEvent i = g.seen
  hit : g.index a (xs.length + 2) = some i
  invite : ∃ p, g.net.msg i = .add x p
  absentBefore : ∀ j ∈ g.net.dag.past i, (g.net.materialize (g.net.dag.atEvent j)).key x = none
  previous : ∀ u ∈ a :: xs, g.net.dag.past i ⊆ g.inbox u
  sent : g.inbox a = g.seen

variable {g : Public.Group U P} {a x : U} {xs : List U}

theorem Roster.missing (h : Roster a xs g) {u : U} (out : u ∉ a :: xs) :
    (g.net.materialize g.seen).key u = none := by
  cases val : (g.net.materialize g.seen).key u with
  | none => rfl
  | some p => exact (out ((h.members u).mp ⟨p, val⟩)).elim

theorem Joined.create (a : U) (p : P.PK) : Joined a [] (Public.Group.create a p) := by
  constructor
  · constructor
    · simp [Public.Group.count, Public.Group.base, Public.Group.sent, Public.Group.create]
    · change occupied ((Public.Group.create a p).net.materialize ∅) = _
      rw [Network.start]
      rfl
    · intro u
      change ((Public.Group.create a p).net.materialize ∅).Member u ↔ _
      rw [Network.start]
      by_cases eq : u = a <;>
        simp [Tree.createGroup, Tree.Member, Tree.key, Public.Group.create, eq]
    · exact fun _ _ _ hj ↦ False.elim (Finset.notMem_empty _ hj)
  · exact fun _ _ ↦ rfl

namespace Joined

variable (h : Joined a xs g) (p : P.PK)
include h

theorem creator : g.inbox a = g.seen := h.sync _ List.mem_cons_self

theorem current : g.tree a = g.net.materialize g.seen := by rw [Public.Group.tree, h.creator]

theorem allowed (out : x ∉ a :: xs) :
    (((g.tree a).key a).isSome && ((g.tree a).key x).isNone) = true := by
  rw [h.current, Option.isSome_iff_exists.mpr ((h.members a).mpr List.mem_cons_self),
    h.missing out]
  rfl

theorem added :
    let d := g.publish a (.add x p)
    d.net.materialize d.seen = (g.net.materialize g.seen).addMember x p := by
  let d := g.publish a (.add x p)
  have past : d.net.dag.past g.rank = g.seen := (parents_new _ _ _).trans h.creator
  have view : d.net.dag.atEvent g.rank = d.seen := congrArg (insert g.rank) past
  have msg : d.net.msg g.rank = .add x p := ite_eq_left rfl
  change d.net.materialize d.seen = _
  have old : d.net.materialize g.seen = g.net.materialize g.seen :=
    (g.unchanged a (.add x p)).materialize
  rw [← view, Network.at_event, past, old, msg]
  rfl

omit h in
theorem old_view {j : Nat} (seen : j ∈ g.seen) :
    let d := g.publish a (.add x p)
    d.net.materialize (d.net.dag.atEvent j) = g.net.materialize (g.net.dag.atEvent j) := by
  have stable := g.unchanged a (.add x p)
  let N := g.network a (.add x p)
  change N.materialize (N.dag.atEvent j) = _
  have eq : N.dag.atEvent j = g.net.dag.atEvent j := congrArg (insert j) (stable.past j seen)
  rw [eq, (stable.restrict (g.net.dag.event_subset g.closed seen)).materialize]

theorem add_roster (out : x ∉ a :: xs) :
    Roster a (x :: xs) (g.publish a (.add x p)) := by
  have added := h.added (x := x) p
  have missing := h.missing out
  constructor
  · rw [Public.Group.count_new, h.count, List.length_cons]
  · rw [added, occupied_add, h.size, List.length_cons]
  · intro u
    rw [added, Tree.Member, Tree.key_add _ _ _ _ missing]
    by_cases eq : u = x
    · simp [eq]
    · rw [ite_eq_right eq, ← Tree.Member, h.members]
      simp [eq]
  · intro u hu j hj
    have outside : u ∉ a :: xs := fun hv ↦ hu (by simp at hv ⊢; tauto)
    have ne : u ≠ x := fun eq ↦ hu (by simp [eq])
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have past : (g.publish a (.add x p)).net.dag.past g.rank = g.seen :=
        (parents_new _ _ _).trans h.creator
      have view : (g.publish a (.add x p)).net.dag.atEvent g.rank =
          (g.publish a (.add x p)).seen := congrArg (insert g.rank) past
      rw [view, added, Tree.key_add _ _ _ _ missing, ite_eq_right ne, h.missing outside]
    · rw [old_view p hj]
      exact h.absent u outside j hj

theorem pending (out : x ∉ a :: xs) :
    Pending a xs x g.rank (g.publish a (.add x p)) := by
  let d := g.publish a (.add x p)
  have past : d.net.dag.past g.rank = g.seen := (parents_new _ _ _).trans h.creator
  refine ⟨h.add_roster p out, Finset.mem_insert_self _ _, congrArg (insert g.rank) past,
    ?_, ⟨p, ite_eq_left rfl⟩, ?_, ?_, ?_⟩
  · rw [← show g.count a + 1 = xs.length + 2 by rw [h.count], Public.Group.index_new]
  · intro j hj
    rw [past] at hj
    rw [old_view p hj]
    exact h.absent x out j hj
  · intro u hu
    change d.net.dag.past g.rank ⊆ g.advance a u
    rw [past, Public.Group.advance, h.sync u hu]
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  · change g.advance a a = insert g.rank g.seen
    rw [Public.Group.advance, ite_eq_left rfl, h.creator]

end Joined
end Wave
end Proofs.BeeKEM.Security.Live
