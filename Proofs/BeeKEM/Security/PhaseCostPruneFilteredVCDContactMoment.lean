module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Neighborhood (Coord)
open scoped ENNReal

variable {m q n : Nat} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Trace m) (H : Coord m q → Bool) (k : Nat)

def none (r : Nat) : Set (Ω × (Fin r → Ω)) :=
  {v | possible q k (X v.1) = false ∨ ∀ j, hit H k (X v.1) (X (v.2 j)) = false}

noncomputable def attempts (r : Nat) :=
  (μ.prod (Measure.pi fun _ : Fin r ↦ μ)).real (none X H k r)

noncomputable def audit (r : Nat) :=
  attempts μ X H k r + pair μ X H k

noncomputable def chance (r : Nat) (x : Ω) : ℝ :=
  if possible q k (X x) then (1 - degree μ X H k (X x))^r else 1

theorem audit_nonneg (r : Nat) : 0 ≤ audit μ X H k r :=
  add_nonneg measureReal_nonneg measureReal_nonneg

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]

theorem conditional (r : Nat) (x : Ω) :
    (Measure.pi fun _ : Fin r ↦ μ).real (Prod.mk x ⁻¹' none X H k r) =
      chance μ X H k r x := by
  let E := {y | hit H k (X x) (X y) = true}
  rw [chance]
  split
  · rename_i h
    have eq : Prod.mk x ⁻¹' none X H k r = Set.univ.pi (fun _ : Fin r ↦ Eᶜ) := by
      ext a
      simp [none,h,Set.mem_pi,E]
    rw [eq,degree,← probReal_compl_eq_one_sub (Set.to_countable E).measurableSet]
    simp only [measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,ENNReal.toReal_pow]
  rename_i h
  have eq : Prod.mk x ⁻¹' none X H k r = Set.univ := by
    ext a
    simp [none,Bool.eq_false_iff.mpr h]
  rw [eq,probReal_univ]

theorem integral_eq (r : Nat) (x : Ω) :
    (∫ y, (none X H k r).indicator (1 : Ω × (Fin r → Ω) → ℝ) (x,y)
        ∂Measure.pi (fun _ : Fin r ↦ μ)) =
      chance μ X H k r x := by
  rw [← conditional μ X H k r x,
    ← integral_indicator_one (Set.to_countable (Prod.mk x ⁻¹' none X H k r)).measurableSet]
  rfl

theorem chance_integrable (r : Nat) :
    Integrable (chance μ X H k r) μ := by
  let ν := Measure.pi fun _ : Fin r ↦ μ
  have int : Integrable ((none X H k r).indicator (1 : Ω × (Fin r → Ω) → ℝ)) (μ.prod ν) :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have h := int.integral_prod_left
  simp only [ν,integral_eq] at h
  exact h

theorem expectation (r : Nat) :
    attempts μ X H k r = ∫ x, chance μ X H k r x ∂μ := by
  have int : Integrable ((none X H k r).indicator (1 : Ω × (Fin r → Ω) → ℝ))
      (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  rw [attempts,← integral_indicator_one (Set.to_countable _).measurableSet,integral_prod _ int]
  exact integral_congr_ae (Filter.Eventually.of_forall (integral_eq μ X H k r))

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem degree_le (x : Trace m) : degree μ X H k x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem amplify {p : ℝ} {B : Nat} (z : Nat) (nn : 0 ≤ p) (le : p ≤ 1)
    (rich : 1 ≤ B * p) : (1-p)^(B*(z+1)) ≤ 1/(2:ℝ)^(z+1) := by
  have lower : 2 ≤ (1+p)^B := by
    exact le_trans (by linarith : (2:ℝ) ≤ 1+B*p) (one_add_mul_le_pow (by linarith) B)
  have scale : 2 * (1-p)^B ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right lower (pow_nonneg (sub_nonneg.mpr le) B)).trans
    rw [← mul_pow]
    apply pow_le_one₀
    · exact mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg p]
  rw [← one_div_pow,pow_mul]
  apply pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr le) _)
  linarith

theorem rescue {p : ℝ} {C : Nat} (le : p ≤ 1)
    (low : ((2*C : Nat) : ℝ) * p < 1) : 1 ≤ 2 * (1-p)^C := by
  push_cast at low
  have h : 1 + (C:ℝ)*(-p) ≤ (1 + -p)^C := one_add_mul_le_pow (by linarith) _
  rw [sub_eq_add_neg]
  nlinarith

theorem audit_le (B z : Nat) :
    audit μ X H k (B*(z+1)) ≤ penalty μ X H k B + 1 / (2:ℝ)^(z+1) := by
  let E := {x : Ω | avoid μ X H k (X x) B}
  let δ : ℝ := 1 / (2:ℝ)^(z+1)
  have c : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have le (x) : chance μ X H k (B*(z+1)) x ≤ E.indicator 1 x + δ := by
    have p : 0 ≤ degree μ X H k (X x) := measureReal_nonneg
    have up := degree_le μ X H k (X x)
    by_cases bad : x ∈ E
    · rw [Set.indicator_of_mem bad,Pi.one_apply]
      apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ δ from by unfold δ; positivity))
      rw [chance]
      split
      · exact pow_le_one₀ (sub_nonneg.mpr up) (sub_le_self _ p)
      exact le_rfl
    have yes : possible q k (X x) = true :=
      Bool.eq_true_of_not_eq_false fun h ↦ bad (Or.inl h)
    rw [Set.indicator_of_notMem bad,zero_add,chance,ite_eq_left yes]
    exact amplify z p up (le_of_not_gt fun h ↦ bad (Or.inr h))
  rw [audit,penalty,add_right_comm (single _ _ _ _ _),expectation]
  apply add_le_add_left
  have real := (Set.to_countable E).measurableSet
  have h := integral_mono (chance_integrable μ X H k _) (c.add (integrable_const δ)) le
  simp only [Pi.add_apply] at h
  rw [integral_add c (integrable_const δ),integral_indicator_one real,integral_const,probReal_univ,
    one_smul] at h
  exact h

theorem penalty_le (C : Nat) :
    penalty μ X H k (2*C) ≤ 2*audit μ X H k C := by
  let E := {x : Ω | avoid μ X H k (X x) (2*C)}
  have c : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have le (x) : E.indicator 1 x ≤ 2 * chance μ X H k C x := by
    have up := degree_le μ X H k (X x)
    by_cases bad : x ∈ E
    · rw [Set.indicator_of_mem bad,Pi.one_apply,chance]
      split
      · rename_i ok
        exact rescue up (Or.resolve_left bad (by simp [ok]))
      norm_num
    rw [Set.indicator_of_notMem bad,chance]
    split
    · exact mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr up) _)
    norm_num
  rw [audit,penalty,mul_add,expectation]
  apply add_le_add
  · have h := integral_mono c ((chance_integrable μ X H k C).const_mul 2) le
    rw [integral_indicator_one (Set.to_countable E).measurableSet,integral_const_mul] at h
    exact h
  have h : 0 ≤ pair μ X H k := measureReal_nonneg
  linarith

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
