module

public import Proofs.BeeKEM.Security.OracleAtomicGame

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Atomic

open MeasureTheory
open scoped ENNReal

open Cost (Tick)
open IdealSecret
open Batch.Path (Sources)
open OneKey.Meter (Input)
open Single.Meter (Once serve)

variable {P : Suite} {n : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [Countable P.PK] [Countable P.SK]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]

variable {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : Measure P.PK) [IsProbabilityMeasure π]
    (kg : Measure (Batch.Pair P)) [IsProbabilityMeasure kg] (e : P.SK ↪ Bits n)

def FromRoot (F : Batch.Root.Output P n → X → Tick Bool) (c : Output P n) : Prop :=
  ∃ x pk, μ {x} ≠ 0 ∧ π {pk} ≠ 0 ∧ c = fun y u ↦ F (pk,y,u) x

theorem fix_output (F : Batch.Root.Output P n → X → Tick Bool) :
    ∃ c, FromRoot μ π F c ∧
      |Batch.Path.diff (Wave.outputGame (π.prod kg) e μ (fun o x ↦ (F o x).value))| ≤
        outputGap kg e c := by
  let f := fun (b : Bool) (w : X × P.PK × Batch.Pair P × Bits n) ↦
    (F (w.2.1, w.2.2.1.1, if b then e w.2.2.1.2 else w.2.2.2) w.1).value
  let ρ := kg.prod (uniform n)
  have law (b : Bool) :
      Wave.outputGame (π.prod kg) e μ (fun o x ↦ (F o x).value) b =
        (μ.prod (π.prod ρ)).real {x | f b x = true} := by
    have h : MeasurePreserving (Batch.Root.display e b) ((π.prod kg).prod (uniform n))
        (Batch.Root.outputLaw (π.prod kg) e b) := ⟨measurable_of_countable _, rfl⟩
    have g := h.comp ((measurePreserving_prodAssoc π kg (uniform n)).symm _)
    have a := ((MeasurePreserving.id μ).prod g)
    have t := Measure.measurePreserving_swap.comp a
    exact (t.measureReal_preimage
      (Set.to_countable {w | (F w.1 w.2).value = true}).measurableSet.nullMeasurableSet).symm
  obtain ⟨x,hx,s⟩ := fix μ (π.prod ρ) f
  obtain ⟨pk,hp,t⟩ := fix π ρ (fun b w ↦ f b (x,w))
  refine ⟨_,⟨x,pk,hx,hp,rfl⟩,?_⟩
  rw [Batch.Path.diff, law, law]
  exact s.trans t

end Proofs.BeeKEM.Security.Oracle.Atomic
