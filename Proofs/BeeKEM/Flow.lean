module

public import Proofs.BeeKEM.Labels

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} {P : Suite} {K : Keys P} {D : Labels U P}

def Version.Respects (D : Labels U P) (v : Version P) : Prop :=
  ∀ x p, p ∈ v.recipients → D x p → D x v.pk

namespace Tree

variable [DecidableEq U] {u : U} {a b t : Tree U P} {τ : Tape P}

theorem outer_respects {n : Nat} (ha : a.Member u) (hb : b.Protected D)
    (sub : Matches D (a.issues u τ))
    (parent : ∀ x, D x (τ.key n) ↔ a.Member x ∨ b.Member x)
    (dummy : b.resolve = [] → ∀ x, D x (τ.dummy n) → x = u) :
    ((a.plan K u τ).outer K τ n b.resolve).Respects D := by
  intro x p hp hx
  apply (parent x).mpr
  have h : p = τ.key a.depth ∨ p ∈ Version.targets (τ.dummy n) b.resolve := by
    simpa [Plan.outer, Version.recipients, Version.wrap, Function.comp_def] using hp
  rcases h with rfl | hm
  · exact .inl ((top_label ha sub x).mp hx)
  · by_cases empty : b.resolve = []
    · have he : p = τ.dummy n := by simpa [Version.targets, empty] using hm
      have e := dummy empty x (he ▸ hx)
      exact .inl (e ▸ ha)
    · have he : p ∈ b.resolve := by simpa [Version.targets, empty] using hm
      exact .inr (hb.resolve_mem he hx)

theorem plan_respects (ht : t.Protected D) (hu : t.Member u)
    (lab : Matches D (t.issues u τ)) : ∀ v ∈ (t.plan K u τ).path.layers, v.Respects D := by
  induction t with
  | node l r w il ir =>
    have top := top_label hu lab
    obtain ⟨p, hp⟩ := hu
    cases hl : l.key u with
    | none =>
      have hr : r.Member u := ⟨p, by simpa [key, hl] using hp⟩
      have sub : Matches D (r.issues u τ) := fun e he ↦ lab e (by simp [issues, hl, he])
      simp only [plan, hl, ↓reduceIte]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · refine outer_respects hr ht.1 sub (fun x ↦ ?_) (fun h x hx ↦ ?_)
        · simpa [member_node, or_comm, depth] using top x
        · exact (lab (Issue.personal u (τ.dummy (l.depth + 1))) (by simp [issues, hl, h]) x).mp hx
      · exact ir ht.2.1 hr sub v h
    | some q =>
      have hm : l.Member u := ⟨q, hl⟩
      have sub : Matches D (l.issues u τ) := fun e he ↦ lab e (by simp [issues, hl, he])
      simp only [plan, hl, reduceCtorEq, ↓reduceIte]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · refine outer_respects hm ht.2.1 sub (fun x ↦ ?_) (fun h x hx ↦ ?_)
        · simpa [member_node, depth] using top x
        · exact (lab (Issue.personal u (τ.dummy (l.depth + 1))) (by simp [issues, hl, h]) x).mp hx
      · exact il ht.1 hm sub v h
  | _ => simp [plan]

end Tree

def Message.versions : Message U P → List (Version P)
  | .update _ path _ => path.layers
  | _ => []

variable [DecidableEq U] {t : Tree U P} {a : Action U P}

def Action.issues (t : Tree U P) : Action U P → List (Issue U P)
  | .add _ u p => [Issue.personal u p]
  | .remove .. => []
  | .update u τ => t.issues u τ

theorem Action.flow (ht : t.Protected D) (ha : a.Enabled t) (lab : Matches D (a.issues t)) :
    (a.next K t).Protected D ∧ ∀ v ∈ (a.send K t).versions, v.Respects D := by
  cases a with
  | add u x p =>
    have h : ∀ y, D y p → y = x := fun y ↦ (lab (.personal x p) (List.mem_cons_self ..) y).mp
    exact ⟨(ht.grow.fill h).grow, by simp [send, Message.versions]⟩
  | remove => exact ⟨ht.remove _, by simp [send, Message.versions]⟩
  | update => exact ⟨ht.update ha lab, Tree.plan_respects ht ha lab⟩

namespace Trace

def issues (K : Keys P) (t : Tree U P) : List (Action U P) → List (Issue U P)
  | [] => []
  | a :: as => a.issues t ++ issues K (a.next K t) as

def versions (K : Keys P) (t : Tree U P) (as : List (Action U P)) :=
  (messages K t as).flatMap Message.versions

theorem flow {as : List (Action U P)} (ht : t.Protected D) (hl : legal K t as)
    (lab : Matches D (issues K t as)) :
    (run K t as).Protected D ∧ ∀ v ∈ versions K t as, v.Respects D := by
  induction as generalizing t with
  | nil => exact ⟨ht, by simp [versions, messages]⟩
  | cons a as ih =>
    rw [issues, matches_append] at lab
    obtain ⟨h₁, h₂⟩ := Action.flow (K := K) ht hl.1 lab.1
    obtain ⟨h₃, h₄⟩ := ih h₁ hl.2 lab.2
    refine ⟨h₃, fun v hv ↦ ?_⟩
    rw [versions, messages, List.flatMap_cons, List.mem_append] at hv
    exact hv.elim (h₂ v) (h₄ v)

end Trace
end Proofs.BeeKEM
