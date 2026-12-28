module

public import Proofs.BeeKEM.Security.GeneralHistory

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {t b l r a d : Tree U P}
  {u x : U} {τ : Tape P} {v : Version P} {w : List (Version P)} {p q : P.PK}
  {M : Finset U} {ds : List P.PK}

def Account (N : Network U P) (all : View) (x : U) : Tree U P → Prop
  | .node l r w => Account N all x l ∧ Account N all x r ∧
      ∀ v, w = [v] → ∀ p, HasPersonal N all x p → Route (broadcasts N all) p v.pk →
        (l.node r w).key x = some p
  | _ => True

namespace Account

theorem blank (hl : Account N all x l) (hr : Account N all x r) :
    Account N all x (.node l r []) := ⟨hl, hr, by simp⟩

theorem vacant (n : Nat) : Account N all x (Tree.vacant n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact blank ih ih

theorem grow (h : Account N all x t) : Account N all x t.grow := by
  unfold Tree.grow
  split
  · exact h
  · exact blank h (vacant _)

theorem fill (h : Account N all x t) (y : U) (k : P.PK) : Account N all x (t.fill y k) := by
  induction t with
  | empty => trivial
  | node a b w ia ib =>
    rw [Tree.fill]
    split_ifs
    · exact blank h.1 (ib h.2.1)
    · exact blank (ia h.1) h.2.1
    · exact h
  | _ => exact h

theorem add (h : Account N all x t) (y : U) (k : P.PK) : Account N all x (t.addMember y k) :=
  (h.grow.fill y k).grow

theorem remove (h : Account N all x t) (y : U) : Account N all x (t.removeMember y) := by
  induction t with
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | node a b w ia ib =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact blank (ia h.1) (ib h.2.1)
  | _ => exact h

theorem reblank (h : Account N all x t) (xs : List U) : Account N all x (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons y _ ih => exact ih (h.remove y)

theorem finish (h : Account N all x t) : Account N all x (Batch.finish t) := by
  match t with
  | .node _ _ [_] => exact blank h.1 h.2.1
  | .leaf .. => exact blank h (by trivial)
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

theorem swept (h : Account N all x t) (M : Finset U) : Account N all x (sweep M t) := by
  induction t with
  | node a b w ia ib =>
    by_cases mark : marked M (.node a b w) = true
    · rw [sweep.of_marked mark]
      exact blank (ia h.1) (ib h.2.1)
    · rw [sweep.of_clear (Bool.eq_false_iff.mpr mark)]
      exact h
  | _ => exact h

theorem splice_empty (h : Account N all x t) (u : U) (p : P.PK) (ds : List P.PK) :
    Account N all x (t.splice u ⟨p, []⟩ ds) := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> trivial
  | node a b w ia ib =>
    simp only [Tree.splice, List.reverse_nil, List.getElem?_nil]
    split_ifs
    · exact h
    · exact blank h.1 (ib h.2.1)
    · exact blank (ia h.1) h.2.1
  | _ => exact h

theorem back_of_separated (h : Account N all x t) (idx : Indexed N all t) (fresh : SeparatedKeys N ops all)
    (personal : HasPersonal N all x p) (hq : q ∈ t.resolve)
    (route : Route (broadcasts N all) p q) : t.key x = some p := by
  induction t with
  | leaf y k =>
    exact idx.path_key_of_separated fresh ⟨y, idx.owner y k (by simp [Tree.key])⟩ personal hq route
  | node a b w ia ib =>
    have sub (hm : q ∈ a.resolve ++ b.resolve) : (a.node b w).key x = some p := by
      rcases List.mem_append.mp hm with ha | hb
      · simp [Tree.key, ia h.1 idx.left ha]
      · have key := ib h.2.1 idx.right hb
        have absent := (idx.unique.2.2 x).resolve_right (by simp [key])
        simp [Tree.key, absent, key]
    match w with
    | [] | _ :: _ :: _ => exact sub hq
    | [v] =>
      obtain rfl := List.mem_singleton.mp hq
      exact h.2.2 v rfl p personal route
  | _ => contradiction

theorem outer_of_separated (hl : Account N all x l) (hr : Account N all x r)
    (idx : Indexed N all (.node l r [v])) (fresh : SeparatedKeys N ops all)
    (cover : ∀ q ∈ v.recipients, Registered N all q ∨ Internal (broadcasts N all) q →
      q ∈ l.resolve ++ r.resolve) : Account N all x (.node l r [v]) := by
  refine ⟨hl, hr, ?_⟩
  intro z hz p hp path
  cases hz
  have hv := (idx.covered.2.2 v rfl).1
  have reg : Registered N all p := ⟨x, hp⟩
  rcases path.cases_tail with eq | ⟨q, route, a, ha, hq, eq⟩
  · exact (fresh.different.separate p reg ⟨v, hv, eq⟩).elim
  · obtain rfl := fresh.different.same a ha v hv eq
    exact (blank hl hr).back_of_separated idx.blank fresh hp
      (cover q hq (route_source (.inl reg) route)) route

theorem update_of_separated (h : Account N all x t) (fresh : SeparatedKeys N ops all)
    (mem : t.Member u) (pf : t.Perfect) (idx : Indexed N all (t.update K u τ))
    (dummy : ∀ j, 0 < j → j ≤ t.depth → ¬
      (Registered N all (τ.dummy j) ∨ Internal (broadcasts N all) (τ.dummy j))) :
    Account N all x (t.update K u τ) := by
  induction t with
  | leaf => rw [Tree.update, Tree.install]; split <;> trivial
  | node a b w ia ib =>
    obtain ⟨y, hy⟩ := mem
    have spare := dummy (a.depth + 1) (Nat.succ_pos _) (Nat.le_refl _)
    rw [Tree.update, Tree.plan, Tree.install] at idx ⊢
    cases ha : a.key u with
    | none =>
      have hb : b.key u = some y := by simpa [Tree.key, ha] using hy
      have live : b.Member u := ⟨y, hb⟩
      simp only [ha, hb, reduceCtorEq, ↓reduceIte] at idx ⊢
      have top : (b.update K u τ).root = some (b.plan K u τ).path.top := by
        rw [Tree.plan_top, Tree.root_update live]
      have child := ib h.2.1 live pf.2.1 idx.right
        (fun j hj hj' ↦ dummy j hj (by rw [Tree.depth, pf.2.2]; omega))
      apply outer_of_separated h.1 child idx fresh
      intro q hq src
      exact List.mem_append.mpr (List.mem_append.mp
        (outer_recipient (r := a) (K := K) top src spare hq)).symm
    | some z =>
      have live : a.Member u := ⟨z, ha⟩
      simp only [ha, reduceCtorEq, ↓reduceIte] at idx ⊢
      have top : (a.update K u τ).root = some (a.plan K u τ).path.top := by
        rw [Tree.plan_top, Tree.root_update live]
      have child := ia h.1 live pf.1 idx.left
        (fun j hj hj' ↦ dummy j hj (Nat.le_succ_of_le hj'))
      exact outer_of_separated child h.2.1 idx fresh fun _ hq src ↦ outer_recipient (K := K) top src spare hq
  | _ => trivial

theorem next_of_separated {i : Nat} (h : Account N all x (N.materialize (N.dag.past i)))
    (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all) (hi : i ∈ all)
    (past : N.dag.past i ⊆ all) : Account N all x (N.materialize (N.dag.atEvent i)) := by
  have idx := materialize_indexed honest (s := N.dag.atEvent i) (Finset.insert_subset hi past)
  obtain ⟨enabled, send⟩ := honest i hi
  rw [Network.at_event, send, Action.apply_send] at idx ⊢
  cases ha : ops i with
  | add => exact h.add _ _
  | remove => exact h.remove _
  | update u τ =>
    rw [ha] at enabled idx
    exact h.update_of_separated fresh enabled (materialize_fits _ _).perfect idx (fresh.spare hi u τ ha)

theorem back (h : Account N all x t) (idx : Indexed N all t) (fresh : Fresh N ops all)
    (personal : HasPersonal N all x p) (hq : q ∈ t.resolve)
    (route : Route (broadcasts N all) p q) : t.key x = some p :=
  h.back_of_separated idx fresh.separated personal hq route

theorem outer (hl : Account N all x l) (hr : Account N all x r)
    (idx : Indexed N all (.node l r [v])) (fresh : Fresh N ops all)
    (cover : ∀ q ∈ v.recipients, Registered N all q ∨ Internal (broadcasts N all) q →
      q ∈ l.resolve ++ r.resolve) : Account N all x (.node l r [v]) :=
  outer_of_separated hl hr idx fresh.separated cover

theorem update (h : Account N all x t) (fresh : Fresh N ops all)
    (mem : t.Member u) (pf : t.Perfect) (idx : Indexed N all (t.update K u τ))
    (dummy : ∀ j, 0 < j → j ≤ t.depth → ¬
      (Registered N all (τ.dummy j) ∨ Internal (broadcasts N all) (τ.dummy j))) :
    Account N all x (t.update K u τ) :=
  h.update_of_separated fresh.separated mem pf idx dummy

theorem next {i : Nat} (h : Account N all x (N.materialize (N.dag.past i)))
    (honest : N.Honest K ops all) (fresh : Fresh N ops all) (hi : i ∈ all)
    (past : N.dag.past i ⊆ all) : Account N all x (N.materialize (N.dag.atEvent i)) :=
  h.next_of_separated honest fresh.separated hi past

theorem merge (src : Account N all x (.node a d [v]))
    (dst : Indexed N all (Tree.mergeNode l r w ds (some v)))
    (hl : Account N all x (sweep M l)) (hr : Account N all x (sweep M r))
    (keep : (marked M l || marked M r) = false →
      (a.node d []).Member x → (l.node r []).Member x) :
    Account N all x (sweep M (Tree.mergeNode l r w ds (some v))) := by
  simp only [Tree.mergeNode] at dst ⊢
  split
  · split
    · rename_i eq cover
      simp only [eq, cover, ↓reduceIte] at dst
      rw [sweep]
      split
      · exact blank hl hr
      · rename_i clean
        refine ⟨hl, hr, ?_⟩
        intro z hz p hp path
        cases hz
        have hx := src.2.2 v rfl p hp path
        obtain ⟨q, hq⟩ := keep (Bool.eq_false_iff.mpr clean) ⟨p, hx⟩
        obtain ⟨y, hy, route⟩ := dst.up (x := x) (p := q) hq
        have same : y = v.pk := List.mem_singleton.mp hy
        have old := src.2.2 v rfl q (dst.owner x q hq) (same ▸ route)
        have eqpk := Option.some.inj (old.symm.trans hx)
        simpa only [Tree.key, sweep.key, eqpk] using hq
    · rw [sweep]
      simp only [ite_self]
      exact blank hl hr
  · rw [sweep]
    split
    · exact blank hl hr
    · exact ⟨hl, hr, by simp⟩

end Account
end Proofs.BeeKEM.Security
