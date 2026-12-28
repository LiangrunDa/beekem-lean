module

public import Proofs.BeeKEM.Trace
public import Proofs.BeeKEM.Refinement
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} {P : Suite}

structure Issue (U : Type) (P : Suite) where
  pk : P.PK
  audience : U → Prop

def Issue.personal (u : U) (p : P.PK) : Issue U P := ⟨p, fun x ↦ x = u⟩

abbrev Labels (U : Type) (P : Suite) := U → P.PK → Prop

def Matches (D : Labels U P) (es : List (Issue U P)) : Prop :=
  ∀ e ∈ es, ∀ x, D x e.pk ↔ e.audience x

theorem matches_append {D : Labels U P} {a b : List (Issue U P)} :
    Matches D (a ++ b) ↔ Matches D a ∧ Matches D b := by
  simp [Matches, or_imp, forall_and]

def audience (es : List (Issue U P)) : Labels U P :=
  fun x p ↦ ∃ e ∈ es, e.pk = p ∧ e.audience x

theorem matches_of_fresh {es : List (Issue U P)} (fresh : (es.map Issue.pk).Nodup) :
    Matches (audience es) es := by
  intro e he x
  constructor
  · rintro ⟨f, hf, eq, h⟩
    exact List.inj_on_of_nodup_map fresh hf he eq ▸ h
  · exact fun h ↦ ⟨e, he, rfl, h⟩

namespace Tree

variable [DecidableEq U] {t l r : Tree U P} {D : Labels U P}

def Protected (D : Labels U P) : Tree U P → Prop
  | .empty | .tomb _ => True
  | .leaf u p => ∀ x, D x p → x = u
  | .node a b w => a.Protected D ∧ b.Protected D ∧
      ∀ v, w = [v] → ∀ x, D x v.pk → (node a b w).Member x

theorem member_node {w : List (Version P)} {x : U} :
    (node l r w).Member x ↔ l.Member x ∨ r.Member x := by
  cases hl : l.key x <;> simp [Member, key, hl]

theorem protected_blank (hl : l.Protected D) (hr : r.Protected D) :
    (node l r []).Protected D := ⟨hl, hr, by simp⟩

theorem Protected.resolve_mem (ht : t.Protected D) {p : P.PK} (hp : p ∈ t.resolve)
    {x : U} (hx : D x p) : t.Member x := by
  induction t with
  | empty | tomb => contradiction
  | leaf u q =>
    rw [resolve, List.mem_singleton] at hp
    exact ⟨q, by simp [key, ht x (hp ▸ hx)]⟩
  | node a b vs ia ib =>
    match vs with
    | [v] =>
      rw [resolve, List.mem_singleton] at hp
      exact ht.2.2 v rfl x (hp ▸ hx)
    | [] | _ :: _ :: _ =>
      exact member_node.mpr ((List.mem_append.mp hp).imp (ia ht.1) (ib ht.2.1))

theorem protected_vacant (n : Nat) : (vacant (U := U) n).Protected D := by
  induction n with
  | zero => trivial
  | succ n ih => exact protected_blank ih ih

theorem Protected.grow (ht : t.Protected D) : t.grow.Protected D := by
  unfold Tree.grow
  split
  · exact ht
  · exact protected_blank ht (protected_vacant _)

theorem Protected.fill (ht : t.Protected D) {u : U} {p : P.PK} (h : ∀ x, D x p → x = u) :
    (t.fill u p).Protected D := by
  induction t with
  | empty => exact h
  | node l r w il ir =>
    rw [Tree.fill]
    split_ifs
    · exact protected_blank ht.1 (ir ht.2.1)
    · exact protected_blank (il ht.1) ht.2.1
    · exact ht
  | _ => exact ht

theorem Protected.remove (ht : t.Protected D) (u : U) : (t.removeMember u).Protected D := by
  induction t with
  | leaf =>
    rw [removeMember]
    split
    · trivial
    · exact ht
  | node l r w il ir =>
    rw [removeMember]
    split
    · exact ht
    · exact protected_blank (il ht.1) (ir ht.2.1)
  | _ => exact ht

def issues (u : U) (τ : Tape P) : Tree U P → List (Issue U P)
  | .node l r w =>
    let d := l.depth + 1
    let leftEmpty := l.key u = none
    let peers := if leftEmpty then l.resolve else r.resolve
    let sub := if leftEmpty then r.issues u τ else l.issues u τ
    ⟨τ.key d, (node l r w).Member⟩ ::
      ((if peers.isEmpty then [Issue.personal u (τ.dummy d)] else []) ++ sub)
  | _ => [Issue.personal u (τ.key 0)]

theorem top_label {u : U} {τ : Tape P} (hu : t.Member u)
    (lab : Matches D (t.issues u τ)) (x : U) : D x (τ.key t.depth) ↔ t.Member x := by
  obtain ⟨p, hp⟩ := hu
  cases t with
  | empty | tomb => contradiction
  | leaf a b =>
    simp [key] at hp
    obtain ⟨rfl, _⟩ := hp
    simpa [depth, Member, key, Issue.personal] using
      lab (Issue.personal u (τ.key 0)) (by simp [issues]) x
  | node l r w =>
    exact lab ⟨τ.key (l.depth + 1), (node l r w).Member⟩ (List.mem_cons_self ..) x

theorem Protected.update {K : Keys P} {u : U} {τ : Tape P} (ht : t.Protected D) (hu : t.Member u)
    (lab : Matches D (t.issues u τ)) : (t.update K u τ).Protected D := by
  induction t with
  | empty | tomb => obtain ⟨_, hp⟩ := hu; contradiction
  | leaf a q =>
    obtain ⟨_, hp⟩ := hu
    simp [key] at hp
    obtain ⟨rfl, _⟩ := hp
    rw [Tree.update, install, ite_eq_left rfl]
    exact fun x h ↦ (lab (Issue.personal u (τ.key 0)) (List.mem_cons_self ..) x).mp h
  | node l r w il ir =>
    have top : ∀ v, ((node l r w).update K u τ).root = some v →
        ∀ x, D x v → ((node l r w).update K u τ).Member x := by
      intro v hv x hx
      rw [root_update hu, Option.some.injEq] at hv
      have hm := (top_label hu lab x).mp (hv.symm ▸ hx)
      exact (Action.membership (a := .update u τ) hu x).mpr ⟨.inl hm, by simp [Action.Removes]⟩
    obtain ⟨p, hp⟩ := hu
    have roots {a b : Tree U P} {vs : List (Version P)}
        (e : (node l r w).update K u τ = node a b vs) (ha : a.Protected D) (hb : b.Protected D) :
        ((node l r w).update K u τ).Protected D := by
      rw [e] at top ⊢
      refine ⟨ha, hb, fun v h ↦ ?_⟩
      subst vs
      exact top _ rfl
    cases hl : l.key u with
    | none =>
      have hr : r.key u = some p := by simpa [key, hl] using hp
      have sub : Matches D (r.issues u τ) := by
        intro y hy
        apply lab
        simp [issues, hl, hy]
      refine roots (vs := ((node l r w).plan K u τ).path.layers.take 1) ?_
        ht.1 (ir ht.2.1 ⟨p, hr⟩ sub)
      simp only [Tree.update, plan, install, hl, hr, reduceCtorEq, ↓reduceIte]
      rfl
    | some q =>
      have sub : Matches D (l.issues u τ) := by
        intro y hy
        apply lab
        simp [issues, hl, hy]
      refine roots (vs := ((node l r w).plan K u τ).path.layers.take 1) ?_
        (il ht.1 ⟨q, hl⟩ sub) ht.2.1
      simp only [Tree.update, plan, install, hl, reduceCtorEq, ↓reduceIte]
      rfl

end Tree
end Proofs.BeeKEM
