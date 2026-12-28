module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanTrack

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {t b l r a d : Tree U P}
  {u x : U} {τ : Tape P} {v : Version P} {w : List (Version P)} {p q : P.PK}
  {M : Finset U} {ds : List P.PK}

namespace Through

variable {via goal : P.PK}

theorem back (h : Through N all x p via goal t) (idx : Indexed N all t) (fresh : SeparatedKeys N ops all)
    (start : Begins N all x p via) (personal : HasPersonal N all x p) (hq : q ∈ t.resolve)
    (route : Route (broadcasts N all) via q) (last : Route (broadcasts N all) q goal) :
    t.key x = some p := by
  induction t with
  | leaf y k =>
    exact idx.path_key_of_separated fresh ⟨y, idx.owner y k (by simp [Tree.key])⟩ personal hq (start.path.trans route)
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
      exact h.2.2 v rfl personal route last
  | _ => contradiction

theorem outer (hl : Through N all x p via goal l) (hr : Through N all x p via goal r)
    (idx : Indexed N all (.node l r [v])) (fresh : SeparatedKeys N ops all)
    (start : Begins N all x p via)
    (atStart : v.pk = via → (l.node r [v]).key x = some p)
    (cover : ∀ q ∈ v.recipients, Registered N all q ∨ Internal (broadcasts N all) q →
      q ∈ l.resolve ++ r.resolve) : Through N all x p via goal (.node l r [v]) := by
  refine ⟨hl, hr, ?_⟩
  intro z hz hp path last
  cases hz
  have hv := (idx.covered.2.2 v rfl).1
  have reg : Registered N all p := ⟨x, hp⟩
  rcases path.cases_tail with eq | ⟨q, route, a, ha, hq, eq⟩
  · exact atStart eq
  · obtain rfl := fresh.different.same a ha v hv eq
    exact (blank hl hr).back idx.blank fresh start hp
      (cover q hq (route_source (.inl reg) (start.path.trans route))) route (.head ⟨a,ha,hq,rfl⟩ last)

theorem update (h : Through N all x p via goal t) (fresh : SeparatedKeys N ops all)
    (mem : t.Member u) (pf : t.Perfect) (idx : Indexed N all (t.update K u τ))
    (start : Begins N all x p via)
    (born : ∀ z ∈ (t.plan K u τ).path.layers, z ∈ broadcasts N all →
      z.pk = via → x = u ∧ p = τ.key 0)
    (dummy : ∀ j, 0 < j → j ≤ t.depth → ¬
      (Registered N all (τ.dummy j) ∨ Internal (broadcasts N all) (τ.dummy j))) :
    Through N all x p via goal (t.update K u τ) := by
  induction t with
  | leaf => rw [Tree.update, Tree.install]; split <;> trivial
  | node a b w ia ib =>
    have own (v) (hv : v ∈ ((a.node b w).plan K u τ).path.layers)
        (published : v ∈ broadcasts N all) (eq : v.pk = via) :
        ((a.node b w).update K u τ).key x = some p := by
      obtain ⟨e,f⟩ := born v hv published eq
      rw [Tree.key_update mem,e,f,ite_eq_left rfl]
    obtain ⟨y, hy⟩ := mem
    have spare := dummy (a.depth + 1) (Nat.succ_pos _) (Nat.le_refl _)
    rw [Tree.update, Tree.plan, Tree.install] at idx ⊢
    unfold Tree.update Tree.install at own
    rw [Tree.plan] at born own
    cases ha : a.key u with
    | none =>
      have hb : b.key u = some y := by simpa [Tree.key, ha] using hy
      have live : b.Member u := ⟨y, hb⟩
      simp only [ha, hb, reduceCtorEq, ↓reduceIte] at idx born own ⊢
      have top : (b.update K u τ).root = some (b.plan K u τ).path.top := by
        rw [Tree.plan_top, Tree.root_update live]
      have child := ib h.2.1 live pf.2.1 idx.right
        (fun z hz ↦ born z (List.mem_cons_of_mem _ hz))
        (fun j hj hj' ↦ dummy j hj (by rw [Tree.depth, pf.2.2]; omega))
      apply outer h.1 child idx fresh start (own _ List.mem_cons_self (idx.covered.2.2 _ rfl).1)
      intro q hq src
      exact List.mem_append.mpr (List.mem_append.mp
        (outer_recipient (r := a) (K := K) top src spare hq)).symm
    | some z =>
      have live : a.Member u := ⟨z, ha⟩
      simp only [ha, reduceCtorEq, ↓reduceIte] at idx born own ⊢
      have top : (a.update K u τ).root = some (a.plan K u τ).path.top := by
        rw [Tree.plan_top, Tree.root_update live]
      have child := ia h.1 live pf.1 idx.left
        (fun z hz ↦ born z (List.mem_cons_of_mem _ hz))
        (fun j hj hj' ↦ dummy j hj (Nat.le_succ_of_le hj'))
      exact outer child h.2.1 idx fresh start (own _ List.mem_cons_self (idx.covered.2.2 _ rfl).1) fun _ hq src ↦
        outer_recipient (K := K) top src spare hq
  | _ => trivial

theorem next {i : Nat} (h : Through N all x p via goal (N.materialize (N.dag.past i)))
    (honest : N.Honest K ops all) (fresh : SeparatedKeys N ops all) (hi : i ∈ all)
    (past : N.dag.past i ⊆ all) (start : Begins N all x p via) : Through N all x p via goal (N.materialize (N.dag.atEvent i)) := by
  have idx := materialize_indexed honest (s := N.dag.atEvent i) (Finset.insert_subset hi past)
  obtain ⟨enabled, send⟩ := honest i hi
  rw [Network.at_event, send, Action.apply_send] at idx ⊢
  cases ha : ops i with
  | add => exact h.add _ _
  | remove => exact h.remove _
  | update u τ =>
    rw [ha] at enabled idx
    refine h.update fresh enabled (materialize_fits _ _).perfect idx start ?_ (fresh.spare hi u τ ha)
    intro z hz _ eq
    have same := start.born i hi u _ _ (by rw [send,ha,Action.send]) z hz eq
    simpa only [Tree.plan_personal] using same

end Through

end Proofs.BeeKEM.Security
