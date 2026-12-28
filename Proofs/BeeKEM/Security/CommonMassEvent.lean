module

public import Proofs.BeeKEM.Security.CommonMassPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat) (p : Transcript (User m) → Prop)

def event (b : Bool) : Set (Coins Ω (Bits n)) :=
  {ω | p (Public.visible ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω))}

theorem first : event D f B k p true =
    Position.stage (D.derivedView f B k) p 0 := by
  ext ω
  rw [event, Position.stage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, D.derived_tree]
  rw [show Controller.schedule (fun _ ↦ true) ω.2 = ReadTree.cut 0 ω.2 by
    funext e j z
    simp [Controller.schedule, ReadTree.cut]]
  rfl

theorem ideal (x : Ω) :
    FreshTape.series (uniform n) (Prod.mk x ⁻¹' event D f B k p false) =
    FreshTape.series (uniform n) {t | p ((D.derivedView f B k x).eval
      (ReadTree.indexed (fun e _ ↦ e) t))} := by
  let out := fun p ↦ f x p.op (D.rootOutput x p)
  let I := D.publicInputs x
  have eq := ReadTree.change_index (uniform n) p (I.tree_fresh out k (B x))
    (I.tree_once (B x) k out).by_position
  refine Eq.trans (congrArg _ ?_) eq
  ext t
  simp only [event, Set.mem_preimage, Set.mem_ofPred_eq, D.derived_tree]
  rfl

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
theorem measurable (b : Bool) : MeasurableSet (event D f B k p b) := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (B x) k (fun _ ↦ b)
    (fun t ↦ p (Public.visible t))).preimage (measurable_const.prodMk measurable_id)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem last (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    law μ (uniform n) (event D f B k p false) =
      law μ (uniform n) (Position.stage (D.derivedView f B k) p (q+1)) := by
  rw [law, Measure.prod_apply (measurable D f B k p false),
    Measure.prod_apply (Position.stage_past _ _ (q+1)).measurableSet]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine Eq.trans (ideal D f B k p x) (congrArg _ ?_)
  ext t
  simp only [Position.stage, Set.mem_ofPred_eq, Set.mem_preimage, Data.derivedView,
    ((D.publicInputs x).tree_bounded k (queries x) _).last]

omit [IsProbabilityMeasure μ] in
theorem endpoint (queries : ∀ x, Game.QueryBound (B x) (q+1)) (b : Bool) :
    (law μ (uniform n)).real (event D f B k p b) =
    (law μ (uniform n)).real (Position.stage (D.derivedView f B k) p (cut q b)) := by
  cases b
  · exact congrArg ENNReal.toReal (last D f B k p μ queries)
  · rw [first]; rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass
