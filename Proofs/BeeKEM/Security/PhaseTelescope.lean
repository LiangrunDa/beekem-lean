module

public import Proofs.BeeKEM.Security.PhaseTape
public import Proofs.BeeKEM.Security.WaveAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge Finset Batch.Path

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem select_interval (n N : Nat) (hN : 0 < N) (u : Nat → Nat)
    (E : Nat → Set (Coins Ω (Bits n))) :
    ∃ i : Fin N, |(law μ (uniform n)).real (E (u 0)) - (law μ (uniform n)).real (E (u N))| ≤
      (N : ℝ) * |(law μ (uniform n)).real (E (u i.val)) -
        (law μ (uniform n)).real (E (u (i.val+1)))| := by
  let p (i : Nat) := (law μ (uniform n)).real (E (u i))
  obtain ⟨i,hi,top⟩ := exists_max_image (range N) (fun j ↦ |p j - p (j+1)|)
    (nonempty_range_iff.mpr hN.ne')
  exact ⟨⟨i,mem_range.mp hi⟩,Hybrid.telescope p N (fun j hj ↦ top j (mem_range.mpr hj))⟩

theorem select_prefix (n N : Nat) (hN : 0 < N) (u : Nat → Nat)
    (E : Nat → Set (Coins Ω (Bits n))) (meas : ∀ j, MeasurableSet (E j)) :
    ∃ i : Fin N, ∃ p : Fin (u i.val) → Bits n,
      |(law μ (uniform n)).real (E (u 0)) - (law μ (uniform n)).real (E (u N))| ≤
        (N : ℝ) * |(law μ (uniform n)).real (attach p ⁻¹' E (u i.val)) -
          (law μ (uniform n)).real (attach p ⁻¹' E (u (i.val+1)))| := by
  obtain ⟨i,top⟩ := select_interval μ n N hN u E
  obtain ⟨p,ok⟩ := exists_prefix μ n (u i.val) (meas (u i.val)) (meas (u (i.val+1)))
  exact ⟨i,p,top.trans (mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg N))⟩

variable (n N : Nat) (u : Nat → Nat) (E : Nat → Set (Coins Ω (Bits n)))

local notation "ρ" => law μ (uniform n)

noncomputable def prefixRate (i : Fin N) (b : Bool) : ℝ :=
  ∑ p : Fin (u i.val) → Bits n,
    (ρ).real (attach p ⁻¹' E (if b then u i.val else u (i.val+1))) *
      (block (uniform n) (u i.val)).real {p}

variable (meas : ∀ j, MeasurableSet (E j))
include meas

theorem prefixRate_eq (i : Fin N) (b : Bool) :
    prefixRate μ n N u E i b = (ρ).real (E (if b then u i.val else u (i.val+1))) :=
  (split_real μ (uniform n) (u i.val) (meas _)).symm

theorem sum_signed :
    (ρ).real (E (u 0)) - (ρ).real (E (u N)) = ∑ i : Fin N, diff (prefixRate μ n N u E i) := by
  rw [← sum_range_sub' (fun j ↦ (ρ).real (E (u j))) N, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by simp only [diff,prefixRate_eq μ n N u E meas,ite_true,Bool.false_eq_true,ite_false]

theorem average_signed :
    (ρ).real (E (u 0)) - (ρ).real (E (u N)) =
      (N : ℝ) * diff (Wave.average (prefixRate μ n N u E)) := by
  rw [Wave.average_signed,sum_signed μ n N u E meas]

theorem average_gap :
    |(ρ).real (E (u 0)) - (ρ).real (E (u N))| =
      (N : ℝ) * |diff (Wave.average (prefixRate μ n N u E))| := by
  rw [average_signed μ n N u E meas,abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ _)]

theorem weighted_bound :
    |(ρ).real (E (u 0)) - (ρ).real (E (u N))| ≤
      ∑ i : Fin N, ∑ p : Fin (u i.val) → Bits n,
        |(ρ).real (attach p ⁻¹' E (u i.val)) - (ρ).real (attach p ⁻¹' E (u (i.val+1)))| *
          (block (uniform n) (u i.val)).real {p} := by
  rw [sum_signed μ n N u E meas]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  simp only [diff,prefixRate, ite_true,Bool.false_eq_true,ite_false,← sum_sub_distrib,← sub_mul]
  exact (abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun _ _ ↦ by rw [abs_mul,abs_of_nonneg measureReal_nonneg])

theorem select_random (hN : 0 < N) :
    ∃ i : Fin N, |(ρ).real (E (u 0)) - (ρ).real (E (u N))| ≤
      (N : ℝ) * |diff (prefixRate μ n N u E i)| := by
  obtain ⟨i,top⟩ := select_interval μ n N hN u E
  exact ⟨i, by simpa only [diff,prefixRate_eq μ n N u E meas,ite_true,Bool.false_eq_true,ite_false] using top⟩

end Proofs.BeeKEM.Security.Live.Phase
