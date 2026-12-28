module

public import Proofs.BeeKEM.Security.LotteryCostRetrySample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory
open AddressSampler (finite)

variable {Ω : Type} [MeasurableSpace Ω] {u : Nat} (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem average_prob {E : Set (Fin u × Ω)} (me : MeasurableSet E) :
    ((finite (Fin u)).prod μ).real E = mean (fun s ↦ μ.real (Prod.mk s ⁻¹' E)) := by
  rw [measureReal_def, Measure.prod_apply me, finite, Measure.uniformOfFinset,
    lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← Finset.mul_sum,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), mean, div_eq_mul_inv, mul_comm]
  rfl

theorem mean_mono {p q : Fin u → ℝ} (le : ∀ j, p j ≤ q j) : mean p ≤ mean q :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ le j) (by positivity)

theorem except (pos : 0 < u) {δ : ℝ} (nn : 0 ≤ δ) (E : Set Ω) (T : Fin u → Set Ω)
    (me : MeasurableSet E) (mt : ∀ s, MeasurableSet (T s))
    (point : ∀ x, x ∉ E → (∑ s, (T s).indicator (1 : Ω → ℝ) x) ≤ (u : ℝ) * δ) :
    mean (fun s ↦ μ.real (T s)) ≤ μ.real E + δ := by
  have result := endpoints pos (δ := δ) μ E (fun s ↦ T s ∪ E) me (fun s ↦ (mt s).union me)
  have limit : mean (fun s ↦ μ.real (T s ∪ E)) - μ.real E ≤ δ := by
    apply And.right ∘ result
    refine ae_of_all _ fun x ↦ ?_
    by_cases h : x ∈ E
    · have all : ∀ s, x ∈ T s ∪ E := fun _ ↦ Or.inr h
      have good : (0 : ℝ) ≤ u * δ := mul_nonneg (Nat.cast_nonneg _) nn
      simp [Set.indicator_of_mem, all, h, good]
    · have eq : ∀ s, (T s ∪ E).indicator (1 : Ω → ℝ) x = (T s).indicator 1 x := by
        intro s
        by_cases j : x ∈ T s
        · rw [Set.indicator_of_mem (show x ∈ T s ∪ E from Or.inl j), Set.indicator_of_mem j]
        · have none : x ∉ T s ∪ E := fun hx ↦ hx.elim j h
          rw [Set.indicator_of_notMem none, Set.indicator_of_notMem j]
      simp only [eq, Set.indicator_of_notMem h, mul_zero, sub_zero]
      exact ⟨Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _,
        point x h⟩
  rw [add_comm]
  exact (mean_mono (fun _ ↦ measureReal_mono Set.subset_union_left)).trans
    (sub_le_iff_le_add.mp limit)

variable {m q w a r : Nat} (C : Menu m q w) (k : Nat)

def extra (t : Transcript (User m)) (B : Menu m q u) : Prop :=
  clear q k t = true ∧ screen B k t = false

theorem screen_failed (B : Menu m q u) (t : Transcript (User m)) (bad : screen B k t = false) :
    Game.Accept k true t := by
  by_contra no
  exact Bool.false_ne_true (bad.symm.trans ((screen_iff B k t).mpr fun _ sc ↦ (no sc.1).elim))

theorem screen_split (B : Menu m q u) (t : Transcript (User m)) :
    Residual.outside (screen B k) k t ↔
      Residual.outside (clear q k) k t ∨ extra k t B := by
  constructor
  · intro h
    cases ok : clear q k t with
    | false => exact Or.inl ⟨h.1,ok⟩
    | true => exact Or.inr ⟨ok,h.2⟩
  · rintro (h|h)
    · exact ⟨h.1, Bool.eq_false_iff.mpr fun ok ↦
        Bool.false_ne_true (h.2.symm.trans (clears B k t ok))⟩
    · exact ⟨screen_failed k B t h.2, h.2⟩

def sparseEvent (t : Transcript (User m)) (a : Nat) : Prop :=
  clear q k t = true ∧ ¬ Rich C k t a

theorem sparse_bound (pos : 0 < a) (rep : 0 < r)
    (tr : Ω → Transcript (User m))
    (ms : MeasurableSet {x | sparseEvent C k (tr x) a})
    (mt : ∀ s, MeasurableSet {x | extra k (tr x) (table C (Nat.mul_pos pos rep) s)}) :
    mean (fun s ↦ μ.real {x | extra k (tr x) (table C (Nat.mul_pos pos rep) s)}) ≤
      μ.real {x | sparseEvent C k (tr x) a} + delta q r := by
  apply except μ (total C _) (delta_nonneg q r) _ _ ms mt
  intro x hx
  by_cases ok : clear q k (tr x) = true
  · have rich : Rich C k (tr x) a := by
      by_contra no
      exact hx ⟨ok,no⟩
    have bound := missing C k (tr x) pos rep rich
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, extra, ok, true_and,
      Pi.one_apply, Finset.sum_boole]
    change ((uncovered C k (tr x) (Nat.mul_pos pos rep)).card : ℝ) ≤ _
    rw [delta, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^r)).mpr
    rw [mul_comm, mul_comm _ ((q+1 : Nat) : ℝ)]
    exact_mod_cast bound
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, extra, ok, Bool.false_eq_true, false_and, ite_false,
      Finset.sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (delta_nonneg _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
