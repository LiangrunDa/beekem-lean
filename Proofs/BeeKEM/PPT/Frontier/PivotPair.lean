module

public import Proofs.BeeKEM.PPT.Frontier.PivotPairBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped symmDiff

section FiniteMeasure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {s t u v : Set α}

theorem measure_sub_sdiff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real s - μ.real t = μ.real (s \ t) - μ.real (t \ s) := by
  rw [← measureReal_inter_add_sdiff (μ := μ) (s := s) ht,
    ← measureReal_inter_add_sdiff (μ := μ) (s := t) hs, Set.inter_comm t s, add_sub_add_left_eq_sub]

theorem measure_cross_bound (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hu : MeasurableSet u) (hv : MeasurableSet v) :
    |(μ.real s - μ.real t) - (μ.real u - μ.real v)| ≤ 2 * μ.real ((s ∆ u) ∪ (t ∆ v)) := by
  rw [sub_sub_sub_comm, two_mul]
  have forward := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
    hs.nullMeasurableSet hu.nullMeasurableSet
  have backward := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
    ht.nullMeasurableSet hv.nullMeasurableSet
  exact (abs_sub _ _).trans (add_le_add (forward.trans (measureReal_mono Set.subset_union_left))
    (backward.trans (measureReal_mono Set.subset_union_right)))

end FiniteMeasure

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (e : Nat) (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits) (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

local notation "μ" => law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))

theorem gateRate_rowMiss (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) (d₀ j : Nat) (b : Bool) :
    gateRate e d hh S z k f A d₀ j b = (μ).real (rowMiss e d hh S z k f A d₀ j b) :=
  gateRate_missed e d hh S z k f A lim d₀ j b

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem changed_rate (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) (d₀ j i : Nat) (b : Bool) :
    gateRate e d hh S z k f A d₀ j b - gateRate e d hh S z k f A d₀ i b =
      (μ).real (changed e d hh S z k f A d₀ j i b) -
      (μ).real (changed e d hh S z k f A d₀ i j b) := by
  rw [gateRate_rowMiss e d hh S z k f A lim, gateRate_rowMiss e d hh S z k f A lim]
  exact measure_sub_sdiff μ (rowMiss_measurable e d hh S z k f A d₀ j b)
    (rowMiss_measurable e d hh S z k f A d₀ i b)

theorem cross_bound (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) (d₀ i : Nat) :
    |(gateRate e d hh S z k f A d₀ (i+1) true - gateRate e d hh S z k f A d₀ i true) -
      (gateRate e d hh S z k f A d₀ (i+1) false - gateRate e d hh S z k f A d₀ i false)| ≤
      2 * (μ).real (cross e d hh S z k f A d₀ i) := by
  rw [changed_rate e d hh S z k f A lim, changed_rate e d hh S z k f A lim]
  have measurable := changed_measurable e d hh S z k f A d₀
  exact measure_cross_bound μ (measurable (i+1) i true) (measurable i (i+1) true)
    (measurable (i+1) i false) (measurable i (i+1) false)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
