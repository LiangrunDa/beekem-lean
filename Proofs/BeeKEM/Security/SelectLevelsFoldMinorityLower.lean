module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinorityBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open Finset
open scoped ENNReal

namespace Opposing

variable {X I : Type} [Fintype I] [DecidableEq I]

variable (μ : Weights X) (p : X → Prop) (A B : X → Finset I)

variable {r n : Nat} {M : ℝ≥0∞}

theorem lower (ok : ∀ x, p x → Disjoint (A x) (B x))
    (upper : ∀ T, (n:ℝ≥0∞) * μ.value (fits p A B T) ≤ M)
    (pos : M ≠ 0) (fin : M ≠ ⊤) (large : M ≤ (r:ℝ≥0∞) * μ.value p) :
    n ≤ r * 2^((mixed μ p A B).card+1) := by
  obtain ⟨T,best⟩ := recover μ p A B ok
  let C := (2:ℝ≥0∞)^((mixed μ p A B).card+1)
  have h : (n:ℝ≥0∞) * M ≤ ((r:ℝ≥0∞) * C) * M := by
    calc
      _ ≤ (n:ℝ≥0∞) * (r * (C * μ.value (fits p A B T))) :=
        mul_le_mul_right (large.trans (mul_le_mul_right best _)) _
      _ = (r * C) * (n * μ.value (fits p A B T)) := by ac_rfl
      _ ≤ (r * C) * M := mul_le_mul_right (upper T) _
  have bound := (ENNReal.mul_le_mul_iff_left pos fin).mp h
  unfold C at bound
  exact_mod_cast bound

omit [DecidableEq I] in
theorem members {i : I} (yes : i ∈ mixed μ p A B) :
    (∃ x, p x ∧ i ∈ A x) ∧ (∃ x, p x ∧ i ∈ B x) := by
  have atSide (D : X → Finset I)
      (big : μ.value p < (Fintype.card I:ℝ≥0∞) * (2 * weight μ p D i)) :
      ∃ x, p x ∧ i ∈ D x := by
    by_contra no
    have eq : (fun x ↦ p x ∧ i ∈ D x) = fun _ ↦ False := by
      funext x
      exact propext (iff_false_intro (not_exists.mp no x))
    rw [weight,eq,μ.empty,mul_zero,mul_zero] at big
    exact big.not_ge bot_le
  have big := (mixed_iff μ p A B i).mp yes
  exact ⟨atSide A big.1,atSide B big.2⟩

end Opposing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
