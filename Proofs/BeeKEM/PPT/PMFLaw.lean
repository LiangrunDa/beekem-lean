module

public import Proofs.BeeKEM.PPT.Tests
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret Oracle.RandomBits

variable {A Y : Type} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    (p : Program A) (ν : Measure Y) [IsProbabilityMeasure ν] (f : Bool → A → Y → Bool)

theorem tape_first (b : Bool) :
    ((IdealSecret.uniform p.width).prod ν).real {x | p.run (f b) x = true} =
      (((IdealSecret.uniform p.width).toPMF.bind fun t ↦
        ν.toPMF.map (fun y ↦ p.run (f b) (t,y))) true).toReal := by
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable _).measurableSet, lintegral_countable', PMF.bind_apply]
  refine tsum_congr fun t ↦ ?_
  rw [mul_comm, Measure.toPMF_apply,
    ← PMF.toMeasure_apply_singleton _ true (measurableSet_singleton _),
    PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (measurableSet_singleton _),
    Measure.toPMF_toMeasure]
  rfl

theorem sampling_order (b : Bool) :
    ((IdealSecret.uniform p.width).toPMF.bind fun t ↦
      ν.toPMF.map (fun y ↦ p.run (f b) (t,y))) =
    (ν.toPMF.bind fun y ↦ (IdealSecret.uniform p.width).toPMF.map
      (fun t ↦ p.run (f b) (t,y))) :=
  PMF.bind_comm (IdealSecret.uniform p.width).toPMF ν.toPMF
    (fun t y ↦ PMF.pure (p.run (f b) (t,y)))

theorem challenge_first (b : Bool) :
    ((IdealSecret.uniform p.width).prod ν).real {x | p.run (f b) x = true} =
      ((ν.toPMF.bind fun y ↦ (IdealSecret.uniform p.width).toPMF.map
        (fun t ↦ p.run (f b) (t,y))) true).toReal := by
  rw [tape_first p ν f b, sampling_order p ν f b]

end Proofs.BeeKEM.Security.PPT
