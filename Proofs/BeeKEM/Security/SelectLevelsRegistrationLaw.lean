module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationTest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Oracle Oracle.Paper
open Oracle.RandomBits (Program)

variable {P : Suite} {n r : Nat}

variable {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

theorem lastTwo :
    MeasurePreserving (fun x : Fin 3 → α ↦ (x 1,x 2))
      (Measure.pi fun _ ↦ μ) (μ.prod μ) := by
  let split := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0
  have first : MeasurePreserving Prod.snd (μ.prod (Measure.pi fun _ : Fin 2 ↦ μ))
      (Measure.pi fun _ : Fin 2 ↦ μ) := measurePreserving_snd
  exact (measurePreserving_piFinTwo (fun _ ↦ μ)).comp (first.comp split)

variable [Countable α] [MeasurableSingletonClass α]

theorem differ (bit : α → Bool) (fair : ∀ b, μ.real {x | bit x = b} = 1/2) :
    (Measure.pi fun _ : Fin 2 ↦ μ).real {x | bit (x 0) ≠ bit (x 1)} = 1/2 := by
  let U (b : Bool) := {x | bit x = b}
  let D := {x : α × α | bit x.1 ≠ bit x.2}
  have law := measurePreserving_piFinTwo (fun _ ↦ μ)
  have eq : (Measure.pi fun _ : Fin 2 ↦ μ).real {x | bit (x 0) ≠ bit (x 1)} =
      (μ.prod μ).real D :=
    congrArg ENNReal.toReal (law.measure_preimage (Set.to_countable D).measurableSet.nullMeasurableSet)
  have split : D = (U true ×ˢ U false) ∪ (U false ×ˢ U true) := by
    ext x
    simp only [D,U,Set.mem_ofPred_eq,Set.mem_union,Set.mem_prod]
    cases bit x.1 <;> cases bit x.2 <;> simp
  have dis : Disjoint (U true ×ˢ U false) (U false ×ˢ U true) :=
    Set.disjoint_left.mpr fun x l r ↦ (by decide : true ≠ false)
      ((show bit x.1 = true from l.1).symm.trans r.1)
  rw [eq,split,measureReal_union dis (Set.to_countable _).measurableSet,
    measureReal_prod_prod,measureReal_prod_prod]
  simp only [U,fair]
  norm_num

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration
