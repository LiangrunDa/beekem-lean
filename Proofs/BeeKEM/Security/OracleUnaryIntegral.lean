module

public import Proofs.BeeKEM.Security.OracleRandomBitsGame

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

open Live.Wide.Select.Lottery.Retry (mean)
open Live.Wide.Select.Lottery.Retry.Compile (average_prob)

noncomputable def point (t f : Bool) : ℝ :=
  (if t then 1 else 0) - (if f then 1 else 0)

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

noncomputable def signed (f : Bool → X → Bool) : ℝ :=
  μ.real {x | f true x = true} - μ.real {x | f false x = true}

variable [IsProbabilityMeasure μ] [Countable X] [MeasurableSingletonClass X]

theorem integral (f : Bool → X → Bool) :
    signed μ f = ∫ x, point (f true x) (f false x) ∂μ := by
  let Z (b : Bool) := {x | f b x = true}
  have m (b : Bool) := (Set.to_countable (Z b)).measurableSet
  have good (b : Bool) : Integrable ((Z b).indicator (1 : X → ℝ)) μ :=
    (integrable_const 1).indicator (m b)
  change μ.real (Z true) - μ.real (Z false) = _
  rw [← integral_indicator_one (m true),← integral_indicator_one (m false),
    ← integral_sub (good true) (good false)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Z,Set.indicator,point]

theorem square (f : Bool → X → Bool) (g : Bool → X × X → Bool)
    (eq : ∀ x y, point (g true (x,y)) (g false (x,y)) =
      point (f true x) (f false x) * point (f true y) (f false y)) :
    signed (μ.prod μ) g = (Atomic.gap μ f)^2 := by
  rw [show Atomic.gap μ f = |signed μ f| from rfl,sq_abs,integral,integral]
  have h : (fun z ↦ point (g true z) (g false z)) =
      fun z ↦ point (f true z.1) (f false z.1) * point (f true z.2) (f false z.2) :=
    funext fun z ↦ eq z.1 z.2
  rw [h,pow_two]
  exact integral_prod_mul (fun x ↦ point (f true x) (f false x))
    (fun x ↦ point (f true x) (f false x))

variable {n : Nat}

theorem average (f : Bool → Fin n × X → Bool) :
    signed ((finite (Fin n)).prod μ) f = mean (fun i ↦ signed μ (fun b x ↦ f b (i,x))) := by
  rw [signed,average_prob _ (Set.to_countable _).measurableSet,
    average_prob _ (Set.to_countable _).measurableSet,mean,mean,mean,← sub_div,
    ← Finset.sum_sub_distrib]
  rfl

omit [MeasurableSpace X] [IsProbabilityMeasure μ] [Countable X] [MeasurableSingletonClass X] in
theorem covered (f : Fin n → ℝ) (i : Fin n) :
    (f i)^2 ≤ (n : ℝ) * |mean (fun i ↦ (f i)^2)| := by
  have pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) pos.le)
  rw [mean,mul_div_cancel₀ _ pos.ne']
  exact Finset.single_le_sum (f := fun i ↦ (f i)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
