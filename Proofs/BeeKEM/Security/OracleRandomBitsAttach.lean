module

public import Proofs.BeeKEM.Security.OracleRandomBitsGame
public import Proofs.BeeKEM.Security.OracleRandomBitsSamples

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Batch.Path (Sources)
open Atomic (Key Cipher Output)
open Flex.Machine (Address)

variable {A X Y : Type} {Q h r : Nat}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable X] [Countable Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {μ : Measure X}
    (ν : Measure Y) [IsProbabilityMeasure ν]

theorem attached {G : Generator (Address × Nat × X)}
    (law : G.Law ((Averaging.draw Q h).prod ((Position.draw r).prod μ)))
    (F : Address → Nat → X → A) (f : Bool → A → Y → Bool) :
    Atomic.gap ((Averaging.draw Q h).prod ((Position.draw r).prod (μ.prod ν)))
      (fun b w ↦ f b (F w.1 w.2.1 w.2.2.1) w.2.2.2) ≤
    2 * (compile G (fun t ↦ F t.1 t.2.1 t.2.2)).gap ν f := by
  let a := Averaging.draw Q h
  let i := Position.draw r
  have mp := ((MeasurePreserving.id a).prod (measurePreserving_prodAssoc i μ ν)).comp
    (measurePreserving_prodAssoc a (i.prod μ) ν)
  apply le_trans _ (gap_bound G (fun t ↦ F t.1 t.2.1 t.2.2) _ ν law f)
  have eq (b : Bool) := mp.measureReal_preimage
    (Set.to_countable {w | f b (F w.1 w.2.1 w.2.2.1) w.2.2.2 = true}).measurableSet.nullMeasurableSet
  change |(a.prod (i.prod (μ.prod ν))).real _ - (a.prod (i.prod (μ.prod ν))).real _| ≤ _
  rw [← eq true,← eq false]
  exact le_rfl

variable {P : Suite} {n : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [Countable P.PK] [Countable P.SK]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]

theorem local_output (π : Measure P.PK) [IsProbabilityMeasure π]
    (kg : Measure (Batch.Pair P)) [IsProbabilityMeasure kg] (e : P.SK ↪ Bits n)
    {G : Generator (X × P.PK)} (law : G.Law (μ.prod π))
    (F : Batch.Root.Output P n → X → Tick Bool) :
    |Batch.Path.diff (Wave.outputGame (π.prod kg) e μ (fun o x ↦ (F o x).value))| ≤
      2 * outputGap kg e (compile G (fun t y u ↦ F (t.2,y,u) t.1)) := by
  let f := fun (b : Bool) (c : Output P n) (w : Batch.Pair P × Bits n) ↦
    (c w.1.1 (if b then e w.1.2 else w.2)).value
  let u : X × P.PK → Output P n := fun t y v ↦ F (t.2,y,v) t.1
  let ρ := kg.prod (uniform n)
  have eq (b : Bool) :
      Wave.outputGame (π.prod kg) e μ (fun o x ↦ (F o x).value) b =
        ((μ.prod π).prod ρ).real {w | f b (u w.1) w.2 = true} := by
    have h : MeasurePreserving (Batch.Root.display e b) ((π.prod kg).prod (uniform n))
        (Batch.Root.outputLaw (π.prod kg) e b) := ⟨measurable_of_countable _, rfl⟩
    have g := h.comp ((measurePreserving_prodAssoc π kg (uniform n)).symm _)
    have a := ((MeasurePreserving.id μ).prod g).comp (measurePreserving_prodAssoc μ π ρ)
    have t := Measure.measurePreserving_swap.comp a
    exact (t.measureReal_preimage
      (Set.to_countable {w | (F w.1 w.2).value = true}).measurableSet.nullMeasurableSet).symm
  rw [Batch.Path.diff,eq,eq]
  exact gap_bound G u _ ρ law f

end Proofs.BeeKEM.Security.Oracle.RandomBits
