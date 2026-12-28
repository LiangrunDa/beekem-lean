module

public import Proofs.BeeKEM.Security.Certified
public import Mathlib.Logic.Relation

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} {vs : List (Version P)} {t : Tree U P}
  {p q : P.PK} {reg : P.PK → Prop}

def Edge (vs : List (Version P)) (p q : P.PK) : Prop :=
  ∃ v ∈ vs, p ∈ v.recipients ∧ v.pk = q

abbrev Route (vs : List (Version P)) := Relation.ReflTransGen (Edge vs)

theorem route_source (seed : reg p ∨ Internal vs p) (path : Route vs p q) :
    reg q ∨ Internal vs q := by
  rcases path.cases_tail with rfl | ⟨_, _, v, hv, _, he⟩
  · exact seed
  · exact .inr ⟨v, hv, he⟩

inductive Knows (vs : List (Version P)) (seed : P.PK → Prop) : P.PK → Prop where
  | initial {p : P.PK} : seed p → Knows vs seed p
  | step {p : P.PK} (v : Version P) :
      v ∈ vs → p ∈ v.recipients → Knows vs seed p → Knows vs seed v.pk

theorem knows_iff {seed : P.PK → Prop} :
    Knows vs seed q ↔ ∃ p, seed p ∧ Route vs p q := by
  constructor
  · intro h
    induction h with
    | initial h => exact ⟨_, h, .refl⟩
    | step v hv hm _ ih =>
      obtain ⟨p, hp, path⟩ := ih
      exact ⟨p, hp, path.tail ⟨v, hv, hm, rfl⟩⟩
  · rintro ⟨p, hp, path⟩
    induction path with
    | refl => exact .initial hp
    | tail _ h ih =>
      obtain ⟨v, hv, hmem, rfl⟩ := h
      exact .step v hv hmem ih

def Stored (p : P.PK) : Tree U P → Prop
  | .node l r w => Internal w p ∨ Stored p l ∨ Stored p r
  | _ => False

structure DistinctVersions (reg : P.PK → Prop) (vs : List (Version P)) : Prop where
  separate : ∀ p, reg p → ¬ Internal vs p
  same : ∀ v ∈ vs, ∀ w ∈ vs, v.pk = w.pk → v = w

variable [DecidableEq U]

theorem Certified.trace_back (cert : Certified reg vs t) (distinct : DistinctVersions reg vs)
    (unique : t.Unique) (seed : reg p ∨ Internal vs p)
    (hq : q ∈ t.resolve) (path : Route vs p q) :
    (reg p ∧ ∃ x, t.key x = some p) ∨ (Internal vs p ∧ Stored p t) := by
  induction t generalizing q with
  | empty | tomb => contradiction
  | leaf x k =>
    obtain rfl := List.mem_singleton.mp hq
    rcases path.cases_tail with rfl | ⟨_, _, v, hv, _, e⟩
    · exact .inl ⟨cert, x, by simp [Tree.key]⟩
    · exact (distinct.separate _ cert ⟨v, hv, e⟩).elim
  | node l r w il ir =>
    have below {a : P.PK} (ha : a ∈ l.resolve ++ r.resolve) (reach : Route vs p a) :
        (reg p ∧ ∃ x, (l.node r w).key x = some p) ∨
          (Internal vs p ∧ Stored p (l.node r w)) := by
      rcases List.mem_append.mp ha with hl | hr
      · rcases il cert.1 unique.1 hl reach with ⟨hp, x, hx⟩ | ⟨hi, hs⟩
        · exact .inl ⟨hp, x, by simp [Tree.key, hx]⟩
        · exact .inr ⟨hi, .inr (.inl hs)⟩
      · rcases ir cert.2.1 unique.2.1 hr reach with ⟨hp, x, hx⟩ | ⟨hi, hs⟩
        · have hl := (unique.2.2 x).resolve_right (by simp [hx])
          exact .inl ⟨hp, x, by simp [Tree.key, hx, hl]⟩
        · exact .inr ⟨hi, .inr (.inr hs)⟩
    match w with
    | [] | _ :: _ :: _ => exact below hq path
    | [v] =>
      have eq : q = v.pk := List.mem_singleton.mp hq
      subst q
      obtain ⟨hv, cover⟩ := cert.2.2 v rfl
      rcases path.cases_tail with e | ⟨a, route, z, hz, ha, e⟩
      · exact .inr ⟨⟨v, hv, e⟩, .inl ⟨v, List.mem_singleton_self _, e⟩⟩
      · obtain rfl := distinct.same z hz v hv e
        exact below (cover a ha (route_source seed route)) route

def NoRootBelow (rootKey : P.PK → Prop) : Tree U P → Prop
  | .node l r _ => ∀ p, rootKey p → ¬ Stored p l ∧ ¬ Stored p r
  | _ => True

omit [DecidableEq U] in
theorem NoRootBelow.root_only {rootKey : P.PK → Prop} (below : NoRootBelow rootKey t)
    (hp : rootKey p) (hs : Stored p t) (hr : t.root = some q) : p = q := by
  cases t with
  | node l r w =>
    have no := below p hp
    obtain ⟨v, hv, e⟩ := Or.resolve_right hs (not_or.mpr no)
    match w with
    | [] | _ :: _ :: _ => contradiction
    | [a] =>
      obtain rfl := List.mem_singleton.mp hv
      exact e.symm.trans (Option.some.inj hr)
  | _ => contradiction

theorem Certified.blocks {leaked revealed rootKey : P.PK → Prop}
    (cert : Certified reg vs t) (distinct : DistinctVersions reg vs) (unique : t.Unique)
    (hr : t.root = some q) (below : NoRootBelow rootKey t)
    (privateLeaf : ∀ p, leaked p → reg p ∧ ∀ x, t.key x ≠ some p)
    (otherRoot : ∀ p, revealed p → Internal vs p ∧ rootKey p ∧ p ≠ q) :
    ¬ Knows vs (fun p ↦ leaked p ∨ revealed p) q := by
  intro derived
  obtain ⟨p, h, path⟩ := knows_iff.mp derived
  have trace := fun hs ↦ cert.trace_back distinct unique hs
    (by simp [Tree.resolve_of_root hr]) path
  rcases h with hp | hp
  · obtain ⟨regp, out⟩ := privateLeaf p hp
    rcases trace (.inl regp) with ⟨_, x, hx⟩ | ⟨hi, _⟩
    · exact out x hx
    · exact distinct.separate _ regp hi
  · obtain ⟨hi, hg, ne⟩ := otherRoot p hp
    rcases trace (.inr hi) with ⟨regp, _⟩ | ⟨_, hs⟩
    · exact distinct.separate _ regp hi
    · exact ne (below.root_only hg hs hr)

end Proofs.BeeKEM.Security
