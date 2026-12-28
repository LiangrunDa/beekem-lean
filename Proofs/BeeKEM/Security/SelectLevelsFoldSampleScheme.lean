module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixSecurity
public import Proofs.BeeKEM.Security.SelectLevelsSurvey
public import Proofs.BeeKEM.Security.SelectLevelsHoldoutPredict

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

structure Scheme (d w : Nat) where
  Space : Type
  [meas : MeasurableSpace Space]
  μ : Measure Space
  [prob : IsProbabilityMeasure μ]
  Advice : Type
  [options : Countable Advice]
  default : Advice
  good : Advice → Set Space
  measurable : ∀ a, MeasurableSet (good a)
  Value : Type
  [values : Countable Value]
  read : Space → Value
  fiber : ∀ v, MeasurableSet {x | read x = v}
  Cell : Type
  [cells : Fintype Cell]
  size : Fintype.card Cell = d
  Note : Type
  [notes : Fintype Note]
  bits : Fintype.card Note ≤ 2^w
  decode : Note → (Cell → Option Value) → Advice
  compress : ∀ N (x : Fin N → Space), (∃ a, ∀ j, x j ∈ good a) →
    ∃ b : Note, ∃ refs : Cell → Option (Fin N),
      ∀ j, x j ∈ good (decode b (fun c ↦ (refs c).map (fun l ↦ read (x l))))

attribute [instance] Scheme.meas Scheme.prob Scheme.options Scheme.values Scheme.cells Scheme.notes

namespace Scheme

open scoped Classical

variable {d w N : Nat} (E : Scheme d w)

abbrev Code (N : Nat) := E.Note × (E.Cell → Option (Fin N))

theorem count (N : Nat) : Fintype.card (E.Code N) ≤ 2^w*(N+1)^d := by
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,E.size]
  exact Nat.mul_le_mul_right _ E.bits

noncomputable def risk (a : E.Advice) := E.μ.real (E.good a)ᶜ

theorem risk_nonneg (a : E.Advice) : 0 ≤ E.risk a := measureReal_nonneg

theorem risk_le_one (a : E.Advice) : E.risk a ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

def all (a : E.Advice) (J : Type) : Set (J → E.Space) :=
  Set.univ.pi fun _ ↦ E.good a

def common (N : Nat) : Set (Fin N → E.Space) := ⋃ a, E.all a (Fin N)

theorem mem_common (x : Fin N → E.Space) :
    x ∈ E.common N ↔ ∃ a, ∀ j, x j ∈ E.good a := by
  simp only [common,Set.mem_iUnion,all,Set.mem_pi,Set.mem_univ,true_implies]

theorem measurable_all (a : E.Advice) (J : Type) [Fintype J] : MeasurableSet (E.all a J) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ E.measurable _)

theorem measurable_common (N : Nat) : MeasurableSet (E.common N) :=
  MeasurableSet.iUnion fun _ ↦ E.measurable_all _ _

noncomputable def chance (N : Nat) := (Holdout.samples E.μ (Fin N)).real (E.common N)

theorem all_rate (a : E.Advice) (J : Type) [Fintype J] :
    (Holdout.samples E.μ J).real (E.all a J) = (1 - E.risk a)^Fintype.card J := by
  rw [risk,probReal_compl_eq_one_sub (E.measurable a),sub_sub_cancel]
  simp only [measureReal_def,Holdout.samples,all,Measure.pi_pi,prod_const,card_univ,
    ENNReal.toReal_pow]

theorem lower (N : Nat) (a : E.Advice) : 1 - E.chance N ≤ N * E.risk a := by
  have le := measureReal_mono (μ := Holdout.samples E.μ (Fin N))
    (Set.subset_iUnion (fun a ↦ E.all a (Fin N)) a)
  rw [all_rate,Fintype.card_fin] at le
  change (1 - E.risk a)^N ≤ E.chance N at le
  have ge : (-2:ℝ) ≤ -E.risk a := by linarith [E.risk_le_one a]
  have base := one_add_mul_le_pow ge N
  rw [← sub_eq_add_neg] at base
  linarith

end Scheme

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning
