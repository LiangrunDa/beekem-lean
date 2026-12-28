module

public import Proofs.BeeKEM.Security.Averaging
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

namespace Proofs.BeeKEM.Security.Averaging

open MeasureTheory Finset
open scoped ENNReal

variable {A : Type*} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def sites (c L : Nat) : Finset (Nat × Nat) :=
  if c = 0 ∨ L = 0 then {(0, 0)} else range c ×ˢ range (2*L)

theorem sites_nonempty (c L : Nat) : (sites c L).Nonempty := by
  unfold sites
  split
  · exact singleton_nonempty _
  · exact ⟨(0, 0), by simp only [mem_product, mem_range]; omega⟩

noncomputable def draw (c L : Nat) : Measure (Nat × Nat) :=
  Measure.uniformOfFinset (sites c L)

instance draw_probability (c L : Nat) : IsProbabilityMeasure (draw c L) := by
  constructor
  rw [draw, Measure.uniformOfFinset_apply]
  have nz := (card_pos.mpr (sites_nonempty c L)).ne'
  simp [ENNReal.div_self, nz]

theorem draw_apply {c L : Nat} {i : Nat × Nat} (hi : i ∈ sites c L) :
    (draw c L).real {i} = 1 / (sites c L).card := by
  rw [measureReal_def, draw, Measure.uniformOfFinset_apply_singleton_of_mem hi]
  simp

theorem draw_prod [IsProbabilityMeasure μ] (c L : Nat) {s : Set ((Nat × Nat) × Ω)}
    (hs : MeasurableSet s) :
    ((draw c L).prod μ).real s =
      (∑ i ∈ sites c L, μ.real (Prod.mk i ⁻¹' s)) / (sites c L).card := by
  rw [measureReal_def, Measure.prod_apply hs, draw, Measure.uniformOfFinset,
    lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), div_eq_mul_inv, mul_comm]
  rfl

variable {call : A → Bool → Ω → Bool}

noncomputable def primitiveProb (μ : Measure Ω) (call : A → Bool → Ω → Bool) (a : A)
    (b : Bool) : ℝ :=
  μ.real {ω | call a b ω = true}

theorem Slot.play_measurable (meas : ∀ a b, Measurable (call a b)) (s : Slot A) (b : Bool) :
    Measurable fun ω ↦ s.play (fun a ↦ call a b ω) := by
  cases s with
  | idle => exact measurable_const
  | run a inv =>
    cases inv
    · exact meas a b
    · exact (measurable_of_countable (fun bit : Bool ↦ !bit)).comp (meas a b)

def run (c L : Nat) (h : Nat → Nat) (u : Plan A) (call : A → Bool → Ω → Bool)
    (b : Bool) (r : (Nat × Nat) × Ω) : Bool :=
  play c L h u (fun a ↦ call a b r.2) r.1.1 r.1.2

theorem run_measurable (meas : ∀ a b, Measurable (call a b)) (c L : Nat)
    (h : Nat → Nat) (u : Plan A) (b : Bool) : Measurable (run c L h u call b) := by
  apply measurable_from_prod_countable_right
  rintro ⟨i, j⟩
  by_cases live : i < c ∧ j < 2*L
  · simpa only [run, play, ite_eq_left live] using
      Slot.play_measurable meas ((u i).slot L (h i) j) b
  · simp only [run, play, ite_eq_right live]
    exact measurable_const

variable [IsProbabilityMeasure μ]

theorem Slot.play_law (meas : ∀ a b, Measurable (call a b)) (s : Slot A) (b : Bool) :
    μ.real {ω | s.play (fun a ↦ call a b ω) = true} = prob (primitiveProb μ call) s b := by
  cases s with
  | idle => simp [play, prob]
  | run a inv =>
    cases inv with
    | false => rfl
    | true =>
      have hs : MeasurableSet {ω | call a b ω = true} :=
        (meas a b) (measurableSet_singleton true)
      change _ = 1 - μ.real {ω | call a b ω = true}
      rw [← probReal_compl_eq_one_sub hs]
      congr 1
      ext ω
      simp [play]

theorem run_law (meas : ∀ a b, Measurable (call a b)) (c L : Nat)
    (h : Nat → Nat) (u : Plan A) (b : Bool) :
    ((draw c L).prod μ).real {r | run c L h u call b r = true} =
      uniform (primitiveProb μ call) c L h u b := by
  have hs : MeasurableSet {r | run c L h u call b r = true} :=
    (run_measurable meas c L h u b) (measurableSet_singleton true)
  rw [draw_prod c L hs]
  by_cases zero : c = 0 ∨ L = 0
  · rw [uniform_zero _ _ _ _ zero]
    rcases zero with rfl | rfl <;> simp [sites, run, play, Set.preimage]
  · rw [sites, ite_eq_right zero, sum_product, card_product, card_range, card_range, uniform]
    have count : ((c * (2*L) : Nat) : ℝ) = 2 * (c : ℝ) * L := by push_cast; ring
    rw [count]
    congr 1
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
    have live := And.intro (mem_range.mp hi) (mem_range.mp hj)
    simpa only [Set.preimage, Set.mem_ofPred_eq, run, play, ite_eq_left live] using
      Slot.play_law (μ := μ) meas ((u i).slot L (h i) j) b

theorem uniform_eq (meas : ∀ a b, Measurable (call a b)) (c L : Nat) (h : Nat → Nat) :
    uniform (primitiveProb μ call) c L h =
      primitiveProb ((draw c L).prod μ) (fun u ↦ run c L h u call) := by
  funext u b
  exact (run_law meas c L h u b).symm

end Proofs.BeeKEM.Security.Averaging

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory Averaging

variable {U Ω S R Ω₁ Ω₂ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {B C : Type*} {G : Game U Ω S R} {A : Player U R} {μ : Measure Ω} {κ c n : Nat}
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  {H : B → Bool → Ω₁ → Bool} {E : C → Bool → Ω₂ → Bool}
  {h : Nat → Nat} {u : Averaging.Plan B} {v : Averaging.Plan C}

theorem averaged_ki_programs (budget : G.Budget A c n) (hk : 1 ≤ κ)
    (measH : ∀ a b, Measurable (H a b)) (measE : ∀ a b, Measurable (E a b))
    (sim : G.AveragedPaths μ A κ c n (primitiveProb μ₁ H) (primitiveProb μ₂ E) h u v) :
    let L := Nat.clog 2 (n+2)
    G.ki μ A κ ≤ 2 * (c : ℝ) * L *
      (Hybrid.gap (primitiveProb ((draw c L).prod μ₁) (fun a ↦ Averaging.run c L h a H)) u +
        Hybrid.gap (primitiveProb ((draw c L).prod μ₂) (fun a ↦ Averaging.run c L h a E)) v) := by
  have gap := averaged_ki budget hk sim
  rw [uniform_eq measH, uniform_eq measE] at gap
  exact gap

end Proofs.BeeKEM.Security.Game
