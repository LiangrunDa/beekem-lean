module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumChoice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Concentration.Weights

variable {X I J : Type} {B n : Nat}

open Biased (avoids avoids_bound half)

variable [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem repeated [DecidableEq I] (s : Finset I)
    (many : Fintype.card I ≤ B * s.card) (pos : 0 < B) (n : Nat) :
    2^n * (avoids s (B*n)).card ≤ Fintype.card (Fin (B*n) → I) := by
  have est := Nat.pow_le_pow_left (half s many pos) n
  rw [mul_pow,← pow_mul,← pow_mul] at est
  simp only [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (avoids_bound s (B*n))).trans est

theorem extract (μ : Weights X) (p : X → Prop) (f : X → Finset I)
    (many : ∀ x, p x → Fintype.card I ≤ B * (f x).card) (pos : 0 < B) (n : Nat) :
    ∃ v : Fin (B*n) → I,
      (2:ℝ≥0∞)^n * μ.value (fun x ↦ p x ∧ ∀ j, v j ∉ f x) ≤ μ.value p := by
  classical
  obtain ⟨v,le⟩ := μ.rare_choice p (fun x ↦ avoids (f x) (B*n))
    (fun x hx ↦ repeated (f x) (many x hx) pos n)
  exact ⟨v,by simpa only [avoids,mem_filter,mem_univ,true_and,Nat.cast_pow,Nat.cast_ofNat] using le⟩

theorem extract_small (μ : Weights X) (p : X → Prop) (f : X → Finset I)
    (many : ∀ x, p x → Fintype.card I ≤ B * (f x).card) (pos : 0 < B) (z : Nat) :
    ∃ v : Fin (B*(z+2)) → I,
      μ.value (fun x ↦ p x ∧ ∀ j, v j ∉ f x) ≤ ENNReal.ofReal (1 / (2:ℝ)^(z+1)) := by
  obtain ⟨v,le⟩ := μ.extract p f many pos (z+2)
  refine ⟨v,(ENNReal.mul_le_mul_iff_right
    (pow_ne_zero (z+2) (by norm_num : (2:ℝ≥0∞) ≠ 0)) (by finiteness)).mp ?_⟩
  refine le.trans ((μ.bound _).trans ?_)
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),pow_succ (2:ℝ) (z+1)]
  rw [show (2:ℝ)^(z+1) * 2 * (1 / (2:ℝ)^(z+1)) = 2 by field_simp]

end Concentration.Weights

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
