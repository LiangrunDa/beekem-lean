module

public import Proofs.BeeKEM.Security.Certified

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type}

inductive Overlay (recent : P.PK → Prop) : Tree U P → Tree U P → Prop where
  | same (t : Tree U P) : Overlay recent t t
  | leaf (x : U) (p q : P.PK) : Overlay recent (.leaf x p) (.leaf x q)
  | node {a b l r : Tree U P} {before now : List (Version P)} :
      Overlay recent a l → Overlay recent b r → (∃ v ∈ now, recent v.pk) →
      Overlay recent (.node a b before) (.node l r now)

namespace Overlay

variable {recent reg : P.PK → Prop} {vs : List (Version P)} {base cur : Tree U P}
  {K : Keys P} {τ : Tape P} {u : U} {ds : List P.PK}

theorem depth (h : Overlay recent base cur) : cur.depth = base.depth := by
  induction h with
  | node _ _ _ il _ => simp [Tree.depth, il]
  | _ => rfl

theorem perfect (h : Overlay recent base cur) (pf : base.Perfect) : cur.Perfect := by
  induction h with
  | same => exact pf
  | leaf => trivial
  | node l r _ il ir =>
    exact ⟨il pf.1, ir pf.2.1, l.depth.trans (pf.2.2.trans r.depth.symm)⟩

theorem conflict {a b l r : Tree U P} {old w : List (Version P)} {v : Version P}
    (hl : Overlay recent a l) (hr : Overlay recent b r)
    (lc : Certified reg vs l) (rc : Certified reg vs r)
    (prev : ∃ z ∈ w, recent z.pk) (keep : ∀ p, recent p → p ∉ ds)
    (new : recent v.pk) :
    Certified reg vs (Tree.mergeNode l r w ds (some v)) ∧
    Overlay recent (.node a b old) (Tree.mergeNode l r w ds (some v)) := by
  obtain ⟨z, hz, h⟩ := prev
  have mem : z ∈ w.filter (fun p ↦ p.pk ∉ ds) :=
    List.mem_filter.mpr ⟨hz, decide_eq_true (keep _ h)⟩
  unfold Tree.mergeNode
  cases e : w.filter (fun p ↦ p.pk ∉ ds) with
  | nil => rw [e] at mem; contradiction
  | cons t ts =>
    exact ⟨⟨lc, rc, by simp⟩, .node hl hr ⟨v, List.mem_cons_self .., new⟩⟩

variable [DecidableEq U]

theorem key_none (h : Overlay recent base cur) (x : U) :
    cur.key x = none ↔ base.key x = none := by
  induction h with
  | same => rfl
  | leaf => simp [Tree.key]
  | node _ _ _ il ir => simp [Tree.key, il, ir]

theorem first (mem : base.Member u)
    (new : ∀ v ∈ (base.plan K u τ).path.layers, recent v.pk) :
    Overlay recent base (base.update K u τ) := by
  induction base with
  | empty | tomb => obtain ⟨_, hm⟩ := mem; contradiction
  | leaf =>
    rw [Tree.update, Tree.install]
    split
    · exact .leaf ..
    · exact .same _
  | node a b w ia ib =>
    obtain ⟨p, hp⟩ := mem
    rw [Tree.update, Tree.plan, Tree.install]
    rw [Tree.plan] at new
    cases ha : a.key u with
    | none =>
      have hb : b.key u = some p := by simpa [Tree.key, ha] using hp
      simp only [ha, hb, ↓reduceIte, reduceCtorEq] at new ⊢
      have sub := ib ⟨p, hb⟩ (fun v hv ↦ new v (List.mem_cons_of_mem _ hv))
      exact .node (.same _) sub ⟨_, List.mem_cons_self .., new _ (List.mem_cons_self ..)⟩
    | some q =>
      simp only [ha, ↓reduceIte, reduceCtorEq] at new ⊢
      have sub := ia ⟨q, ha⟩ (fun v hv ↦ new v (List.mem_cons_of_mem _ hv))
      exact .node sub (.same _) ⟨_, List.mem_cons_self .., new _ (List.mem_cons_self ..)⟩

theorem extend (h : Overlay recent base cur) (cert : Certified reg vs cur)
    (pf : base.Perfect) (mem : base.Member u)
    (personal : reg (τ.key 0))
    (layers : ∀ v ∈ (base.plan K u τ).path.layers, v ∈ vs ∧ recent v.pk)
    (dummy : ∀ d, 0 < d → d ≤ base.depth →
      ¬ (reg (τ.dummy d) ∨ Internal vs (τ.dummy d)))
    (gone : ∀ p ∈ base.direct u, p ∈ ds) (keep : ∀ p, recent p → p ∉ ds) :
    let after := cur.splice u (base.plan K u τ).path ds
    Certified reg vs after ∧ Overlay recent base after := by
  induction h with
  | same t =>
    dsimp only
    rw [Tree.splice_update pf mem gone]
    exact ⟨cert.update mem personal (fun v hv ↦ (layers v hv).1) dummy pf,
      first mem (fun v hv ↦ (layers v hv).2)⟩
  | leaf x p q =>
    dsimp only
    rw [Tree.splice]
    split
    · exact ⟨personal, .leaf ..⟩
    · exact ⟨cert, .leaf ..⟩
  | @node a b l r old now hl hr prev il ir =>
    obtain ⟨p, hp⟩ := mem
    dsimp only
    rw [Tree.plan, Tree.splice]
    rw [Tree.plan] at layers
    by_cases ha : a.key u = none
    · have hb : b.key u = some p := by simpa [Tree.key, ha] using hp
      have el := (hl.key_none u).mpr ha
      have er : r.key u ≠ none := by simp [hr.key_none, hb]
      simp only [ha, el, er, ↓reduceIte, hl.depth] at layers ⊢
      let m := b.plan K u τ
      let v := m.outer K τ (a.depth+1) a.resolve
      have len : m.path.layers.length = b.depth := Tree.plan_length pf.2.1 u
      have sub := ir cert.2.1 pf.2.1 ⟨p, hb⟩
        (fun z hz ↦ layers z (List.mem_cons_of_mem _ hz))
        (fun d pos le ↦ dummy d pos (by rw [Tree.depth, pf.2.2]; omega))
        (fun q hq ↦ gone q (by simp [Tree.direct, ha, hq]))
      rw [Plan.outer_at _ (len.trans pf.2.2.symm)]
      change Certified reg vs (Tree.mergeNode l
        (r.splice u ⟨m.path.personal, v :: m.path.layers⟩ ds) now ds (some v)) ∧ _
      have eq := Tree.splice_cons (u := u) (ds := ds) (hr.perfect pf.2.1) v
        (m := m.path) (Nat.le_of_eq (hr.depth.trans len.symm))
      change _ ∧ Overlay recent (.node a b old) (Tree.mergeNode l
        (r.splice u ⟨m.path.personal, v :: m.path.layers⟩ ds) now ds (some v))
      rw [eq]
      exact conflict hl sub.2 cert.1 sub.1 prev keep (layers v (List.mem_cons_self ..)).2
    · have el := mt (hl.key_none u).mp ha
      have hm : a.Member u := Option.ne_none_iff_exists'.mp ha
      simp only [ha, el, ↓reduceIte, hl.depth] at layers ⊢
      let m := a.plan K u τ
      let v := m.outer K τ (a.depth+1) b.resolve
      have len : m.path.layers.length = a.depth := Tree.plan_length pf.1 u
      have sub := il cert.1 pf.1 hm
        (fun z hz ↦ layers z (List.mem_cons_of_mem _ hz))
        (fun d pos le ↦ dummy d pos (Nat.le_succ_of_le le))
        (fun q hq ↦ gone q (by simp [Tree.direct, ha, hq]))
      rw [Plan.outer_at _ len]
      change Certified reg vs (Tree.mergeNode
        (l.splice u ⟨m.path.personal, v :: m.path.layers⟩ ds) r now ds (some v)) ∧ _
      have eq := Tree.splice_cons (u := u) (ds := ds) (hl.perfect pf.1) v
        (m := m.path) (Nat.le_of_eq (hl.depth.trans len.symm))
      change _ ∧ Overlay recent (.node a b old) (Tree.mergeNode
        (l.splice u ⟨m.path.personal, v :: m.path.layers⟩ ds) r now ds (some v))
      rw [eq]
      exact conflict sub.2 hr sub.1 cert.2.1 prev keep (layers v (List.mem_cons_self ..)).2

end Overlay
end Proofs.BeeKEM.Security
