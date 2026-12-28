module

public import Proofs.BeeKEM.Security.SelectLevelsClose
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactMoment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact (amplify)

structure Survey (w : Nat) where
  Space : Type
  [meas : MeasurableSpace Space]
  μ : Measure Space
  [prob : IsProbabilityMeasure μ]
  good : Bits w → Set Space
  measurable : ∀ a, MeasurableSet (good a)

attribute [instance] Survey.meas Survey.prob

namespace Survey

variable {w : Nat} (E : Survey w)

noncomputable def risk (a : Bits w) : ℝ := E.μ.real (E.good a)ᶜ

theorem risk_nonneg (a : Bits w) : 0 ≤ E.risk a := measureReal_nonneg

theorem risk_le_one (a : Bits w) : E.risk a ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem exists_best : ∃ a, ∀ u, E.risk a ≤ E.risk u := by
  obtain ⟨a,_,min⟩ := Finset.exists_min_image Finset.univ E.risk Finset.univ_nonempty
  exact ⟨a,fun u ↦ min u (Finset.mem_univ _)⟩

noncomputable def best : Bits w := E.exists_best.choose

theorem best_le (a : Bits w) : E.risk E.best ≤ E.risk a :=
  E.exists_best.choose_spec a

noncomputable def samples (t : Nat) : Measure (Fin t → E.Space) :=
  Measure.pi fun _ ↦ E.μ

instance (t : Nat) : IsProbabilityMeasure (E.samples t) := by
  unfold samples
  infer_instance

def fits (t : Nat) (a : Bits w) : Set (Fin t → E.Space) :=
  Set.pi Set.univ (fun _ ↦ E.good a)

def common (t : Nat) : Set (Fin t → E.Space) := ⋃ a, E.fits t a

theorem mem_common {t : Nat} (x : Fin t → E.Space) :
    x ∈ E.common t ↔ ∃ a, ∀ j, x j ∈ E.good a := by
  simp only [common, Set.mem_iUnion, fits, Set.mem_pi, Set.mem_univ, forall_const]

theorem measurable_common (t : Nat) : MeasurableSet (E.common t) :=
  MeasurableSet.iUnion fun a ↦ MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ E.measurable a)

noncomputable def chance (t : Nat) : ℝ := (E.samples t).real (E.common t)

theorem fits_rate (t : Nat) (a : Bits w) :
    (E.samples t).real (E.fits t a) = (1 - E.risk a)^t := by
  rw [risk, probReal_compl_eq_one_sub (E.measurable a), sub_sub_cancel]
  simp only [measureReal_def,samples,fits,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,ENNReal.toReal_pow]

theorem lower (t : Nat) (a : Bits w) :
    1 - E.chance t ≤ t * E.risk a := by
  have le := measureReal_mono (μ := E.samples t) (Set.subset_iUnion (E.fits t) a)
  rw [fits_rate] at le
  change (1 - E.risk a)^t ≤ E.chance t at le
  have ge : (-2:ℝ) ≤ -E.risk a := by linarith [E.risk_le_one a]
  have base := one_add_mul_le_pow ge t
  rw [← sub_eq_add_neg] at base
  linarith

theorem upper (B : Nat) (high : 1 ≤ B * E.risk E.best) :
    E.chance (B * (w+1)) ≤ 1 / 2 := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : Bits w, 1/(2:ℝ)^(w+1) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [fits_rate]
      exact amplify w (E.risk_nonneg a) (E.risk_le_one a)
        (high.trans (mul_le_mul_of_nonneg_left (E.best_le a) (Nat.cast_nonneg _)))
    _ = 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, IdealSecret.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_succ]
      field_simp

theorem best_bound (B : Nat) (freq : 1 / 2 < E.chance (B * (w+1))) :
    B * E.risk E.best < 1 :=
  lt_of_not_ge fun high ↦ freq.not_ge (E.upper B high)

end Survey

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
