module

public import Proofs.BeeKEM.Security.LivePublicFan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω T : Type} {P : Suite} {n j d : Nat}

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (A : Ω → Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)
    (Q : Ω → Transcript U → Prop)

def idealSet : Set (Coins Ω (Bits n)) :=
  {ω | Q ω.1 (Public.visible ((D.derived f).game.run (A ω.1) k (fun _ ↦ false) ω))}

def possible : Set Ω := {x | ∃ t, (x,t) ∈ D.idealSet f A k Q}

def witnessed (d : Nat) : Set Ω :=
  {x | ReadTree.Witness (uniform n) (Q x) d (D.derivedView f A k x)}

theorem possible_witnessed {x : Ω} (limit : Public.Branching (A x) d)
    (hit : x ∈ D.possible f A k Q) : x ∈ D.witnessed f A k Q d := by
  obtain ⟨t, yes⟩ := hit
  change Q x (Public.visible ((D.derived f).game.run (A x) k (fun _ ↦ false) (x,t))) at yes
  rw [D.derived_tree] at yes
  exact ((D.publicInputs x).tree_fan (fun p ↦ f x p.op (D.rootOutput x p)) k limit).witness yes

theorem witness_lower {x : Ω} (ok : x ∈ D.witnessed f A k Q d) :
    1 ≤ d * FreshTape.series (uniform n) (Prod.mk x ⁻¹' D.idealSet f A k Q) := by
  let out := fun p ↦ f x p.op (D.rootOutput x p)
  change ReadTree.Witness (uniform n) (Q x) d (D.derivedView f A k x) at ok
  have mass := ok.tape (uniform n) ((D.publicInputs x).tree_fresh out k (A x))
  refine mass.trans_eq (congrArg ((d : ℝ≥0∞) * ·) (congrArg _ ?_))
  ext t
  simp only [idealSet, Set.mem_preimage, Set.mem_ofPred_eq, D.derived_tree]
  rfl

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω)

theorem measurable_idealSet : MeasurableSet (D.idealSet f A k Q) := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (A x) k (fun _ ↦ false)
    (fun t ↦ Q x (Public.visible t))).preimage (measurable_const.prodMk measurable_id)

theorem measure_witnessed (d : Nat) :
    μ (D.witnessed f A k Q d) ≤ d * law μ (uniform n) (D.idealSet f A k Q) := by
  rw [law, Measure.prod_apply (D.measurable_idealSet f A k Q),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d),
    ← lintegral_indicator_one (Set.to_countable (D.witnessed f A k Q d)).measurableSet]
  refine lintegral_mono fun x ↦ ?_
  by_cases hit : x ∈ D.witnessed f A k Q d
  · rw [Set.indicator_of_mem hit]
    exact D.witness_lower f A k Q hit
  · rw [Set.indicator_of_notMem hit]
    exact zero_le

theorem measure_possible (d : Nat) :
    μ (D.possible f A k Q) ≤ μ (D.possible f A k Q \ D.witnessed f A k Q d) +
      d * law μ (uniform n) (D.idealSet f A k Q) := by
  have sub : D.possible f A k Q ⊆
      (D.possible f A k Q \ D.witnessed f A k Q d) ∪ D.witnessed f A k Q d :=
    fun _ h ↦ or_iff_not_imp_right.mpr fun no ↦ ⟨h,no⟩
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (D.measure_witnessed f A k Q μ d)))

theorem measure_possible_of_fan (limit : ∀ᵐ x ∂μ, Public.Branching (A x) d) :
    μ (D.possible f A k Q) ≤ d * law μ (uniform n) (D.idealSet f A k Q) := by
  apply le_trans _ (D.measure_witnessed f A k Q μ d)
  exact measure_mono_ae (limit.mono fun _ h ↦ D.possible_witnessed f A k Q h)

end Proofs.BeeKEM.Security.Live.Data
