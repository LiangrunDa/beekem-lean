module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayRoom

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

inductive Follows : Strategy (User m) R → Strategy (User m) R → Prop
  | stop (x y : Bool) : Follows (.stop x) (.stop y)
  | ask {r s : Request (User m)} {A B : R → Strategy (User m) R}
      (same : ∀ w, advance w s = advance w r)
      (fromOld : ∀ x c, s = .challenge x c → r = .challenge x c)
      (get : R → R) (step : ∀ y, Follows (A (get y)) (B y)) : Follows (.ask r A) (.ask s B)

theorem Follows.bound (rel : Follows a b) (ok : a.Within d) : b.Within d := by
  induction rel generalizing d with
  | stop => trivial
  | ask _ _ get _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      intro y
      exact ih y (ok (get y))

theorem Follows.quiet (rel : Follows a b) (ok : Quiet a) : Quiet b := by
  induction rel with
  | stop => trivial
  | ask _ src get _ ih =>
    rw [Quiet] at ok
    refine ⟨fun x c eq ↦ ok.1 x c (src x c eq),fun y ↦ ?_⟩
    exact ih y (ok.2 (get y))

theorem Follows.room (rel : Follows a b) (ok : Room i j w a) : Room i j w b := by
  induction rel generalizing j w with
  | stop => trivial
  | @ask r s A B same src get step ih =>
    rw [Room] at ok ⊢
    refine ⟨?_,?_,fun y ↦ ?_⟩
    · intro x c eq
      have old := src x c eq
      rw [eq,← old]
      exact ok.1 x c old
    · intro x c eq
      obtain ⟨lt,all⟩ := ok.2.1 x c (src x c eq)
      refine ⟨lt,fun y ↦ ?_⟩
      exact ⟨(step y).bound (all (get y)).1,(step y).quiet (all (get y)).2⟩
    rw [same]
    exact ih y (ok.2.2 (get y))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
