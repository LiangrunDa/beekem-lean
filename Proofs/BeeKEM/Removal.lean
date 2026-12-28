module

public import Proofs.BeeKEM.Flow

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} {P : Suite}

inductive Derives (es : List (Issue U P)) (vs : List (Version P)) (x : U) : P.PK → Prop where
  | saved (e : Issue U P) : e ∈ es → e.audience x → Derives es vs x e.pk
  | decrypt (v : Version P) (p : P.PK) :
      v ∈ vs → p ∈ v.recipients → Derives es vs x p → Derives es vs x v.pk

theorem derives_iff {es : List (Issue U P)} {vs : List (Version P)} {x : U} {p : P.PK}
    (flow : ∀ v ∈ vs, v.Respects (audience es)) :
    Derives es vs x p ↔ audience es x p := by
  constructor
  · intro h
    induction h with
    | saved e he hx => exact ⟨e, he, rfl, hx⟩
    | decrypt v q hv hq _ ih => exact flow v hv x q hq ih
  · rintro ⟨e, he, rfl, hx⟩
    exact .saved e he hx

namespace Trace

variable [DecidableEq U] {creator u x : U} {pk p : P.PK} {K : Keys P}
  {as bs : List (Action U P)}

def generated (K : Keys P) (creator : U) (pk : P.PK) (as : List (Action U P)) :=
  Issue.personal creator pk :: issues K (.createGroup creator pk) as

def Fresh (K : Keys P) (creator : U) (pk : P.PK) (as : List (Action U P)) : Prop :=
  ((generated K creator pk as).map Issue.pk).Nodup

theorem root_exclusion (hl : legal K (.createGroup creator pk) as)
    (fresh : Fresh K creator pk as) (hr : (run K (.createGroup creator pk) as).root = some p)
    (out : ¬ (run K (.createGroup creator pk) as).Member x) :
    ¬ Derives (generated K creator pk as) (versions K (.createGroup creator pk) as) x p := by
  have lab := matches_of_fresh (es := generated K creator pk as) fresh
  have start : (Tree.createGroup creator pk).Protected (audience (generated K creator pk as)) :=
    Tree.protected_blank (fun y ↦ (lab (.personal creator pk) (List.mem_cons_self ..) y).mp)
      (by trivial)
  obtain ⟨protect, edges⟩ := flow start hl (fun e he ↦ lab e (List.mem_cons_of_mem _ he))
  intro h
  exact out (protect.resolve_mem (by simp [Tree.resolve_of_root hr]) ((derives_iff edges).mp h))

theorem remove_exclusion
    (hl : legal K (.createGroup creator pk) (as ++ .remove u x :: bs))
    (fresh : Fresh K creator pk (as ++ .remove u x :: bs))
    (skip : ∀ a ∈ bs, ¬ a.Adds x)
    (hr : (run K (.createGroup creator pk) (as ++ .remove u x :: bs)).root = some p) :
    ¬ Derives (generated K creator pk (as ++ .remove u x :: bs))
      (versions K (.createGroup creator pk) (as ++ .remove u x :: bs)) x p := by
  apply root_exclusion hl fresh hr
  rw [run_append]
  exact (remove_correct (legal_append.mp hl).2 skip).1

end Trace
end Proofs.BeeKEM
