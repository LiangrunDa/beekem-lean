module

public import Proofs.BeeKEM.Security.OperationOnce
public import Proofs.BeeKEM.Security.PositionLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller.Numbered

open MeasureTheory IdealSecret SingleChallenge Position

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n : Nat}
    {D : Controller U Ω S R P n} {rank : S → Nat} {q : Nat}
    {A : Game.Player U (Reply n R)} (k : Nat)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω)

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem first (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R))
    (test : Transcript U → Prop) :
    {ω | test (D.source.game.run A k (fun _ ↦ true) ω)} =
      stage (D.tree A k) test 0 := by
  ext ω
  rw [stage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← D.tree_eval k ω.1 A ω.2]
  rw [show Controller.schedule (fun _ ↦ true) ω.2 = ReadTree.cut 0 ω.2 by
    funext e j z
    simp [Controller.schedule, ReadTree.cut]]

variable (num : D.Numbered rank) (queries : Game.QueryBound A q)
include num

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in

theorem ideal_at (A : Game.Player U (Reply n R)) (x : Ω) (test : Transcript U → Prop) :
    FreshTape.series (uniform n) {t | test (D.source.game.run A k (fun _ ↦ false) (x,t))} =
    FreshTape.series (uniform n)
      {t | test ((D.tree A k x).eval (ReadTree.indexed (fun e _ ↦ e) t))} := by
  have eq := ReadTree.change_index (uniform n) test (D.tree_fresh k x A)
    (num.tree_once A k x).by_position
  refine Eq.trans (congrArg _ ?_) eq
  ext t
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← D.tree_eval k x A t]
  rfl

include queries

theorem last (test : Transcript U → Prop) :
    law μ (uniform n) {ω | test (D.source.game.run A k (fun _ ↦ false) ω)} =
      law μ (uniform n) (stage (D.tree A k) test q) := by
  have m := D.source.measurable_joint A k (fun _ ↦ false) (fun t _ ↦ test t)
  rw [law, Measure.prod_apply m, Measure.prod_apply (stage_past _ _ q).measurableSet]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine Eq.trans (num.ideal_at k A x test) (congrArg _ ?_)
  ext t
  simp only [stage, Set.mem_ofPred_eq, Set.mem_preimage, (num.tree_bounded queries k x).last]

variable [IsProbabilityMeasure μ]

theorem test_sum (test : Transcript U → Prop) :
    let ν := law μ (uniform n)
    ν.real {ω | test (D.source.game.run A k (fun _ ↦ true) ω)} -
    ν.real {ω | test (D.source.game.run A k (fun _ ↦ false) ω)} =
    ∑ i ∈ Finset.range q,
      (ν.real (event (D.tree A k) test i true) - ν.real (event (D.tree A k) test i false)) := by
  dsimp only
  rw [first k D A test, measureReal_def, measureReal_def, num.last k μ queries test]
  exact Position.sum test (num.tree_once A k) _ q

theorem ki_sum :
    let ν := law μ (uniform n)
    D.source.game.ki ν A k =
      |∑ i ∈ Finset.range q, (ν.real (event (D.tree A k) (Game.Accept k true) i true) -
        ν.real (event (D.tree A k) (Game.Accept k true) i false))| :=
  congrArg abs (num.test_sum k μ queries (Game.Accept k true))

end Proofs.BeeKEM.Security.Controller.Numbered
