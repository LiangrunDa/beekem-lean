module

public import Proofs.BeeKEM.PPT.Frontier.CensusBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census.Board

open Live

variable {U : Type} {P : Suite} {n : Nat} [DecidableEq U] (B : Board U P n)

theorem route_iff (b : Bool) (s : Public.State U P) (j : Nat)
    (a : Strategy U (Prompt U P n)) (l : Line U) (g : Bool) :
    B.route b s j a = (l,g) ↔ Paths.Follows a (B.script b s j l) g := by
  induction a generalizing s j l with
  | stop => cases l <;> simp [route,script,Paths.Follows]
  | ask r next ih =>
    cases l with
    | nil => simp [route,script,Paths.Follows]
    | cons u l =>
      by_cases eq : r = u
      · subst u
        simp only [route,script,Paths.Follows,Prod.mk.injEq,List.cons.injEq,true_and]
        exact Prod.ext_iff.symm.trans (ih _ _ _ _)
      simp [route,script,Paths.Follows,eq]

private theorem result (b : Bool) (s : Public.State U P) (j : Nat)
    (a : Strategy U (Prompt U P n)) :
    let p := B.route b s j a
    let t := Before.play B.output (B.policy b) B.input B.window s j a
    t.guess = p.2 ∧ (p.2 = true → t = B.finish s p.1) := by
  induction a generalizing s j with
  | stop g =>
    exact ⟨rfl,fun eq ↦ by change g = true at eq; subst g; rfl⟩
  | ask r next ih =>
    let step := B.input.plain B.window s r
    let y := Before.response B.output (B.policy b) r j step
    obtain ⟨guess,done⟩ := ih y step.state (j+r.cost)
    exact ⟨guess,fun yes ↦ congrArg (fun t : Transcript U ↦ t.record r step) (done yes)⟩

theorem win_iff (b : Bool) (a : Strategy U (Prompt U P n)) (E : Transcript U → Prop)
    (yes : ∀ t, E t → t.guess = true) :
    E (B.play b a) ↔ (B.route b (none,∅) 0 a).2 = true ∧
      E (B.finish (none,∅) (B.route b (none,∅) 0 a).1) := by
  obtain ⟨guess,done⟩ := B.result b (none,∅) 0 a
  constructor
  · intro h
    have on := guess.symm.trans (yes _ h)
    exact ⟨on,(congrArg E (done on)).mp h⟩
  rintro ⟨on,h⟩
  exact (congrArg E (done on)).mpr h

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census.Board
