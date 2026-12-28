module

public import Proofs.BeeKEM.Security.SelectLevelsJournalFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Agreement
variable {U Y : Type} [DecidableEq U]

omit [DecidableEq U] in
theorem judge_commute (F G : Test U) (s : Observe.State U) (b : Bool) :
    judge G s (judge F s b) = judge F s (judge G s b) := by
  cases b with
  | false => rfl
  | true =>
    cases f : (F (snapshot s true)).value <;> cases g : (G (snapshot s true)).value <;>
      simp [judge,f,g]

theorem gate_commute (F G : Test U) (s : Observe.State U) (a : Strategy U Y) :
    gate G s (gate F s a) = gate F s (gate G s a) := by
  induction a generalizing s with
  | stop b => rw [gate,gate,gate,gate,judge_commute]
  | ask r next ih =>
    simp only [gate]
    exact congrArg (Strategy.ask r) (funext fun y ↦ ih y _)

theorem wrap_commute (F G : Test U) (A : Game.Player U Y) :
    wrap G (wrap F A) = wrap F (wrap G A) :=
  funext fun y ↦ gate_commute _ _ _ (A y)

theorem preserved (F : Test U) {G : Test U} {A : Game.Player U Y} (ok : wrap G A = A) :
    wrap G (wrap F A) = wrap F A := by
  rw [wrap_commute,ok]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter
