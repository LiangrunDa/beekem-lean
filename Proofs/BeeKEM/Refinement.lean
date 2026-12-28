module

public import Proofs.BeeKEM.Batch

@[expose] public section

namespace Proofs.BeeKEM

variable {P : Suite} {U : Type} {K : Keys P} {τ : Tape P}

namespace Plan

def outer (K : Keys P) (τ : Tape P) (n : Nat) (m : Plan P) (qs : List P.PK) :=
  Version.wrap m.path.top (K.sk m.path.top) (τ.key n) (K.sk (τ.key n))
    (Version.targets (τ.dummy n) qs) (τ.coins n)

theorem outer_at {n : Nat} {m : Plan P} {d : Nat} (qs : List P.PK)
    (h : m.path.layers.length = d) :
    (m.extend K τ n qs).path.layers.reverse[d]? = some (m.outer K τ n qs) := by
  rw [← h]
  change (m.outer K τ n qs :: m.path.layers).reverse[m.path.layers.length]? = _
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

theorem covers {n : Nat} {m : Plan P} {a b : Tree U P}
    (ha : a.root = some m.path.top) :
    ∀ p ∈ a.resolve ++ b.resolve, p ∈ (m.outer K τ n b.resolve).recipients := by
  intro p hp
  rw [Tree.resolve_of_root ha, List.singleton_append, List.mem_cons] at hp
  simpa [outer, Version.recipients, Version.wrap, Function.comp_def] using
    hp.imp_right (Version.mem_targets (τ.dummy n))

end Plan

namespace Tree

variable {t l r : Tree U P} {old : List (Version P)} {ds : List P.PK}

theorem mergeNode_single {v : Version P} (gone : ∀ w ∈ old, w.pk ∈ ds)
    (cover : ∀ p ∈ l.resolve ++ r.resolve, p ∈ v.recipients) :
    mergeNode l r old ds (some v) = .node l r [v] := by
  have no : old.filter (fun w ↦ w.pk ∉ ds) = [] := by
    simpa [List.filter_eq_nil_iff] using gone
  have yes : (l.resolve ++ r.resolve).all (fun p ↦ p ∈ v.recipients) = true :=
    List.all_eq_true.mpr (fun p hp ↦ decide_eq_true (cover p hp))
  simp only [mergeNode, no, yes, ↓reduceIte]

variable [DecidableEq U] {u : U}

theorem splice_cons (ht : t.Perfect) (v : Version P) {m : Patch P}
    (le : t.depth ≤ m.layers.length) :
    t.splice u ⟨m.personal, v :: m.layers⟩ ds = t.splice u m ds := by
  induction t with
  | node a b w ia ib =>
    have hl : a.depth < m.layers.length := le
    have hr : b.depth < m.layers.length := ht.2.2 ▸ hl
    simp only [splice, List.reverse_cons,
      List.getElem?_append_left (show a.depth < m.layers.reverse.length by simpa using hl),
      ia ht.1 (Nat.le_of_lt hl), ib ht.2.1 (Nat.le_of_lt hr)]
  | _ => rfl

theorem splice_update (ht : t.Perfect) (hu : t.Member u)
    (ret : ∀ p ∈ t.direct u, p ∈ ds) :
    t.splice u (t.plan K u τ).path ds = t.update K u τ := by
  induction t with
  | empty | tomb => obtain ⟨_, h⟩ := hu; contradiction
  | leaf => rfl
  | node a b w ia ib =>
    have gone : ∀ v ∈ w, v.pk ∈ ds := fun v hv ↦
      ret _ (List.mem_append_left _ (List.mem_map_of_mem hv))
    obtain ⟨p, hp⟩ := hu
    cases hl : a.key u with
    | some q =>
      have hm : a.Member u := ⟨q, hl⟩
      let m := a.plan K u τ
      let v := m.outer K τ (a.depth + 1) b.resolve
      have len : m.path.layers.length = a.depth := plan_length ht.1 u
      have top : (a.update K u τ).root = some m.path.top := by
        unfold m
        rw [root_update hm, plan_top]
      have sub : ∀ p ∈ a.direct u, p ∈ ds := by
        intro k hk
        apply ret
        simp [direct, hl, hk]
      simp only [update, plan, splice, install, hl, reduceCtorEq, ↓reduceIte]
      rw [Plan.outer_at _ len]
      change mergeNode (a.splice u ⟨m.path.personal, v :: m.path.layers⟩ ds) b w ds (some v) =
        .node (a.update K u τ) b [v]
      rw [splice_cons ht.1 v (m := m.path) (Nat.le_of_eq len.symm), ia ht.1 hm sub]
      exact mergeNode_single gone (Plan.covers top)
    | none =>
      have hr : b.key u = some p := by simpa [key, hl] using hp
      have hm : b.Member u := ⟨p, hr⟩
      let m := b.plan K u τ
      let v := m.outer K τ (a.depth + 1) a.resolve
      have len : m.path.layers.length = b.depth := plan_length ht.2.1 u
      have top : (b.update K u τ).root = some m.path.top := by
        unfold m
        rw [root_update hm, plan_top]
      have sub : ∀ p ∈ b.direct u, p ∈ ds := by
        intro k hk
        apply ret
        simp [direct, hl, hk]
      simp only [update, plan, splice, install, hl, hr, reduceCtorEq, ↓reduceIte]
      rw [Plan.outer_at _ (len.trans ht.2.2.symm)]
      change mergeNode a (b.splice u ⟨m.path.personal, v :: m.path.layers⟩ ds) w ds (some v) =
        .node a (b.update K u τ) [v]
      rw [splice_cons ht.2.1 v (m := m.path) (Nat.le_of_eq len.symm), ib ht.2.1 hm sub]
      apply mergeNode_single gone
      intro y hy
      exact Plan.covers top y (by simpa [List.mem_append, or_comm] using hy)

end Tree

theorem Action.applyOne_send [DecidableEq U] {t : Tree U P} {a : Action U P}
    (ht : t.Perfect) (ha : a.Enabled t) :
    Batch.applyOne t (a.send K t) = a.next K t := by
  cases a with
  | add => simp [Batch.applyOne, send, next, ha.2]
  | remove => rfl
  | update => exact Tree.splice_update ht ha fun _ h ↦ h

end Proofs.BeeKEM
