module

public import Proofs.BeeKEM.PPT.Frontier.InspectBatches

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide

variable {V : Suite} {U : Type} {n b : Nat} {t l r : Tree U V}

namespace TreeStack

def Limited (n : Nat) : Tree U V → Prop
  | .node l r vs => Limited n l ∧ Limited n r ∧ vs.length ≤ n
  | _ => True

namespace Limited

theorem enlarge (h : Limited n t) (le : n ≤ b) : Limited b t := by
  induction t with
  | node l r vs il ir => exact ⟨il h.1, ir h.2.1, h.2.2.trans le⟩
  | _ => trivial

theorem blank (hl : Limited n l) (hr : Limited n r) : Limited n (.node l r []) :=
  ⟨hl,hr,Nat.zero_le _⟩

theorem vacant (d : Nat) : Limited n (Tree.vacant d : Tree U V) := by
  induction d with
  | zero => trivial
  | succ d ih => exact blank ih ih

theorem grow (h : Limited n t) : Limited n t.grow := by
  unfold Tree.grow
  split
  · exact h
  · exact blank h (vacant _)

theorem fill (h : Limited n t) (u : U) (p : V.PK) : Limited n (t.fill u p) := by
  induction t with
  | node l r w il ir =>
    rw [Tree.fill]
    split_ifs
    · exact blank h.1 (ir h.2.1)
    · exact blank (il h.1) h.2.1
    · exact h
  | _ => trivial

theorem add (h : Limited n t) (u : U) (p : V.PK) : Limited n (t.addMember u p) :=
  (h.grow.fill u p).grow

theorem combine (hl : Limited b l) (hr : Limited b r) (vs : List (Version V))
    (ds : List V.PK) (fresh : Option (Version V))
    (cost : ∀ v, fresh = some v → vs.length < b) :
    Limited b (Tree.mergeNode l r vs ds fresh) := by
  cases fresh with
  | none => exact blank hl hr
  | some v =>
    have h := cost v rfl
    have le : (vs.filter (fun w ↦ w.pk ∉ ds)).length ≤ vs.length := List.length_filter_le _ _
    rw [Tree.mergeNode]
    split
    · split
      · exact ⟨hl,hr,by simp only [List.length_singleton]; omega⟩
      · exact blank hl hr
    · rename_i w ws he
      rw [he] at le
      exact ⟨hl,hr,(Nat.succ_le_succ le).trans h⟩

variable [DecidableEq U]

theorem remove (h : Limited n t) (u : U) : Limited n (t.removeMember u) := by
  induction t with
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | node l r w il ir =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact blank (il h.1) (ir h.2.1)
  | _ => exact h

theorem install (h : Limited n t) (u : U) (p : Patch V) :
    Limited (n+1) (t.install u p) := by
  induction t generalizing p with
  | leaf => rw [Tree.install]; split <;> trivial
  | node l r w il ir =>
    have le := (List.length_take_le 1 p.layers).trans (Nat.succ_le_succ (Nat.zero_le n))
    rw [Tree.install]
    split_ifs
    · exact h.enlarge (Nat.le_succ _)
    · exact ⟨h.1.enlarge (Nat.le_succ _), ir h.2.1 p.down, le⟩
    · exact ⟨il h.1 p.down, h.2.1.enlarge (Nat.le_succ _), le⟩
  | _ => trivial

theorem splice (h : Limited n t) (u : U) (p : Patch V) (ds : List V.PK)
    (le : n ≤ b) (cost : p.layers ≠ [] → n < b) : Limited b (t.splice u p ds) := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> trivial
  | node l r vs il ir =>
    have fee (v : Version V) (hv : p.layers.reverse[l.depth]? = some v) : vs.length < b := by
      apply h.2.2.trans_lt
      apply cost
      intro e
      simp [e] at hv
    simp only [Tree.splice]
    split_ifs
    · exact h.enlarge le
    · exact combine (h.1.enlarge le) (ir h.2.1) vs ds _ fee
    · exact combine (il h.1) (h.2.1.enlarge le) vs ds _ fee
  | _ => trivial

theorem message (h : Limited n t) (m : Message U V) :
    Limited (n+1) (m.apply t) ∧ Limited (n+1) (Batch.applyOne t m) := by
  cases m with
  | add x p =>
    have a := (h.add x p).enlarge (Nat.le_succ n)
    refine ⟨a,?_⟩
    rw [Batch.applyOne]
    split
    · exact a
    · exact h.enlarge (Nat.le_succ _)
  | remove x ds =>
    have a := (h.remove x).enlarge (Nat.le_succ n)
    exact ⟨a,a⟩
  | update u p ds =>
    exact ⟨h.install u p, h.splice u p ds (Nat.le_succ n) (fun _ ↦ Nat.lt_succ_self _)⟩

theorem pass (h : Limited n t) (ms : List (Message U V)) :
    Limited (n + ms.length) (Batch.pass t ms) := by
  induction ms generalizing t n with
  | nil => exact h
  | cons m ms ih =>
    rw [List.length_cons, Nat.add_comm ms.length 1, ← Nat.add_assoc]
    exact ih (h.message m).2

theorem reorder (h : Limited n t) (xs : List U) : Limited n (Batch.reorder t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    apply ih (t := Batch.reinsert t x)
    unfold Batch.reinsert
    split
    · exact h
    · exact h.splice _ _ _ le_rfl (fun ne ↦ (ne rfl).elim)

theorem reblank (h : Limited n t) (xs : List U) : Limited n (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (h.remove x)

omit [DecidableEq U] in
theorem finish (h : Limited n t) : Limited n (Batch.finish t) := by
  match t with
  | .leaf .. => exact blank (by trivial) (by trivial)
  | .node _ _ [_] => exact blank h.1 h.2.1
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

theorem merge (h : Limited n t) (ms : List (Message U V)) :
    Limited (n + ms.length) (Batch.merge t ms) :=
  (((h.pass ms).reorder _).reblank _).finish

theorem materialize (N : Network U V) (s : View) : Limited s.card (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prior := ih _ lt
      rw [Network.materialize, dite_eq_left hs]
      dsimp only
      split
      · exact (prior.message _).1.enlarge (Finset.card_lt_card lt)
      · have count : (N.dag.prior s).card + (N.payload s).length = s.card := by
          simpa only [Network.payload, List.length_map, List.length_append, Finset.length_sort]
            using congrArg List.length (prior_append_batch N.dag s)
        exact (prior.merge _).enlarge count.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact blank (by trivial) (by trivial)

theorem direct (h : Limited n t) (per : t.Perfect) (x : U) :
    (t.direct x).length ≤ t.depth * n + 1 := by
  induction t with
  | empty | tomb => exact Nat.zero_le _
  | leaf u p =>
    rw [Tree.direct]
    split
    · exact Nat.le_add_left _ _
    · exact Nat.zero_le _
  | node l r vs il ir =>
    have a := il h.1 per.1
    have b := ir h.2.1 per.2.1
    have c := h.2.2
    rw [← per.2.2] at b
    rw [Tree.depth, Nat.add_mul, Nat.one_mul, Tree.direct, List.length_append, List.length_map]
    split <;> omega

end Limited
end TreeStack

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
