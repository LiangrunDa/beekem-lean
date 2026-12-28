module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleScheme

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Scheme

open scoped Classical

variable {d w N : Nat} (E : Scheme d w)

variable {J : Type}

def train (y : J → E.Value) : Set (J → E.Space) :=
  Set.univ.pi fun j ↦ {x | E.read x = y j}

theorem mem_train {y : J → E.Value} {x : J → E.Space} :
    x ∈ E.train y ↔ ∀ j, E.read (x j) = y j := by
  simp only [train,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_ofPred_eq]

theorem disjoint_train :
    Pairwise (Function.onFun Disjoint (E.train (J := J))) := by
  intro y z ne
  exact Set.disjoint_left.mpr fun _ a b ↦ ne <| funext fun j ↦
    ((E.mem_train.mp a) j).symm.trans (E.mem_train.mp b j)

variable [Fintype J]

theorem measurable_train (y : J → E.Value) : MeasurableSet (E.train y) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ E.fiber _)

theorem train_le : (∑' y : J → E.Value, Holdout.samples E.μ J (E.train y)) ≤ 1 := by
  rw [← measure_iUnion E.disjoint_train E.measurable_train]
  exact prob_le_one

def validate (f : (J → E.Value) → E.Advice) (H : Type) :
    Set ((J → E.Space) × (H → E.Space)) :=
  ⋃ y, (E.train y) ×ˢ E.all (f y) H

variable (f : (J → E.Value) → E.Advice) (H : Type) [Fintype H]

theorem measurable_validate : MeasurableSet (E.validate f H) :=
  MeasurableSet.iUnion fun _ ↦ (E.measurable_train _).prod (E.measurable_all _ _)

theorem validate_le {b : ℝ} (nn : 0 ≤ b)
    (low : ∀ a, (1 - E.risk a)^Fintype.card H ≤ b) :
    ((Holdout.samples E.μ J).prod (Holdout.samples E.μ H)).real (E.validate f H) ≤ b := by
  have each (y : J → E.Value) : Holdout.samples E.μ H (E.all (f y) H) ≤ ENNReal.ofReal b := by
    have le := (E.all_rate (f y) H).trans_le (low _)
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal le)
  have bound : ((Holdout.samples E.μ J).prod (Holdout.samples E.μ H)) (E.validate f H) ≤ ENNReal.ofReal b := by
    refine (measure_iUnion_le _).trans ?_
    calc
      _ ≤ ∑' y, Holdout.samples E.μ J (E.train y) * ENNReal.ofReal b := by
        apply tsum_le_tsum
        intro y
        dsimp only
        rw [Measure.prod_prod]
        exact mul_le_mul_right (each y) _
      _ ≤ ENNReal.ofReal b := by
        rw [ENNReal.tsum_mul_right]
        exact (mul_le_mul_left E.train_le _).trans_eq (one_mul _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal nn)

end Scheme

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning
