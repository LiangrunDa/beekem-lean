module

public import Proofs.BeeKEM.Security.CommonSampleSparse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery.Retry (mean)
open AllowedTargets

variable {P : Suite} {n m q h k L d M u a r w : Nat}

section Mean

variable {Ω : Type} [MeasurableSpace Ω]

theorem integrate (hu : 0 < u) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (T : Fin u → Set Ω) (E U : Set Ω) (δ : ℝ)
    (mt : ∀ s, MeasurableSet (T s)) (me : MeasurableSet E) (mu : MeasurableSet U)
    (le : ∀ x, (∑ s, (T s).indicator (1 : Ω → ℝ) x) ≤ (u : ℝ) *
      ((1 - δ) * E.indicator 1 x + δ * U.indicator 1 x)) :
    mean (fun s ↦ ν.real (T s)) ≤ (1 - δ) * ν.real E + δ * ν.real U := by
  have integralT : ∀ s ∈ Finset.univ, Integrable ((T s).indicator (1 : Ω → ℝ)) ν :=
    fun s _ ↦ (integrable_const (1 : ℝ)).indicator (mt s)
  have integralE : Integrable (fun x ↦ (1 - δ) * E.indicator (1 : Ω → ℝ) x) ν :=
    ((integrable_const (μ := ν) (1 : ℝ)).indicator me).const_mul (1 - δ)
  have integralU : Integrable (fun x ↦ δ * U.indicator (1 : Ω → ℝ) x) ν :=
    ((integrable_const (μ := ν) (1 : ℝ)).indicator mu).const_mul δ
  have bound := integral_mono (integrable_finsetSum _ integralT)
    ((integralE.add integralU).const_mul (u : ℝ)) le
  simp only [Pi.add_apply] at bound
  rw [integral_finsetSum _ integralT, integral_const_mul, integral_add integralE integralU,
      integral_const_mul, integral_const_mul, integral_indicator_one me, integral_indicator_one mu] at bound
  simp_rw [integral_indicator_one (mt _)] at bound
  rw [mean, div_le_iff₀ (by positivity : (0 : ℝ) < (u : ℝ)), mul_comm]
  exact bound

end Mean

variable (C : Menu m q w) (k : Nat) (use : Access m)
    (p : Residual.Rule m) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (A : Derived.Tagged P n m q)

noncomputable def low (a : Nat) : ℝ :=
  (law (draws S m q h) (uniform n)).real (Mass.event (generate m q h hh K e) f
    (fun x ↦ A (Derived.tags x)) k (fun t ↦ p (Mass.positive t) = true ∧
       scarce C k use (Mass.positive t) a) false)

noncomputable def base : ℝ :=
  Mass.active p (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k (draws S m q h) false

noncomputable def cost (a r : Nat) : ℝ :=
  low C k use p hh K e f S A a + error r + max 0 (drift k p hh K e f S A)

theorem cost_nonneg : 0 ≤ cost C k use p hh K e f S A a r :=
  add_nonneg (add_nonneg measureReal_nonneg (error_nonneg _)) (le_max_left _ _)

theorem cost_all : cost C k use (Mass.any m) hh K e f S A a r =
    low C k use (Mass.any m) hh K e f S A a + error r := by
  simp [cost, drift, diff, Mass.active, Mass.event, Mass.any]

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (pos : 0 < a) (rep : 0 < r)

theorem weighted :
    missed (sample C (Nat.mul_pos pos rep)) k use p hh K e f S A false ≤
      (1 - error r) * low C k use p hh K e f S A a + error r * base k p hh K e f S A := by
  let D := generate m q h hh K e
  let t := fun ω : Coins (Draw P m q h) (Bits n) ↦ Public.visible
    ((D.derived f).game.run (A (Derived.tags ω.1)) k (fun _ ↦ false) ω)
  apply integrate (full C (a*r)) _ _ _ _ _ (fun _ ↦ Mass.measurable ..)
    (Mass.measurable ..) (Mass.measurable ..)
  exact point C k use pos rep p t

theorem risk_le :
    risk (sample C (Nat.mul_pos pos rep)) k use p hh K e f S A ≤ cost C k use p hh K e f S A a r := by
  refine add_le_add ((weighted C k use p hh K e f S A pos rep).trans (add_le_add ?_ ?_)) le_rfl
  · exact mul_le_of_le_one_left measureReal_nonneg (sub_le_self _ (error_nonneg _))
  · exact mul_le_of_le_one_right (error_nonneg _) measureReal_le_one

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample
