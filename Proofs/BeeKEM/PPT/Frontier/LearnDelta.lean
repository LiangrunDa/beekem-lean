module

public import Proofs.BeeKEM.PPT.Frontier.LearnExchange

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Live.Wide.Select.Lottery.Retry (mean mean_const mean_diff)
open Live.Wide.Select.Common.Sample (mean_add mean_le)
open Batch.Path (diff)

variable {w n L : Nat} (hw : 0 < w)
    (G : Bool → Fin w → Prop) (R : Bool → Fin w → Fin w → Prop)
    (A : Bool → Fin w → Prop) (B : Fin (w^n) → Bool → Fin w → Prop)
    (self : ∀ b x, G b x → R b x x)
    (packed : ∀ b, ∀ U : Finset (Fin w), (∀ x ∈ U, G b x) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ R b x y) → U.card ≤ L)
    (sub : ∀ v b x, A b x → B v b x)
    (extra : ∀ v b x, B v b x → ¬ A b x →
      G b x ∧ ¬ ∃ j : Fin n, R b x (finFunctionFinEquiv.symm v j))

include hw self packed sub extra

open Classical in
theorem delta_single :
    ENNReal.ofReal |(mean fun v ↦ diff fun b ↦ mean fun x ↦ if B v b x then (1 : ℝ) else 0) -
      (diff fun b ↦ mean fun x ↦ if A b x then (1 : ℝ) else 0)| ≤
      ENNReal.ofReal ((L : ℝ) / ((n : ℝ) + 1)) := by
  let base (b : Bool) := mean fun x ↦ if A b x then (1 : ℝ) else 0
  let trial v (b : Bool) := mean fun x ↦ if B v b x then (1 : ℝ) else 0
  let loss (b : Bool) (v : Fin (w^n)) := mean fun x ↦
    if G b x ∧ ¬ ∃ j : Fin n, R b x (finFunctionFinEquiv.symm v j) then (1 : ℝ) else 0
  let avg (b : Bool) := mean fun v ↦ trial v b
  let bound := (L : ℝ) / ((n : ℝ) + 1)
  have point (b : Bool) (v : Fin (w^n)) :
      base b ≤ trial v b ∧ trial v b ≤ base b + loss b v := by
    constructor
    · refine mean_le fun x ↦ ?_
      by_cases a : A b x
      · rw [ite_eq_left a, ite_eq_left (sub v b x a)]
      rw [ite_eq_right a]
      split <;> norm_num
    · dsimp only [base, trial, loss]
      rw [← mean_add]
      refine mean_le fun x ↦ ?_
      by_cases a : A b x
      · rw [ite_eq_left a, ite_eq_left (sub v b x a)]
        split <;> norm_num
      rw [ite_eq_right a]
      by_cases y : B v b x
      · rw [ite_eq_left y, ite_eq_left (extra v b x y a), zero_add]
      rw [ite_eq_right y]
      split <;> norm_num
  have interval (b : Bool) : base b ≤ avg b ∧ avg b ≤ base b + bound := by
    have size : 0 < w^n := Nat.pow_pos hw
    constructor
    · exact (mean_const size (base b)).symm.le.trans (mean_le fun v ↦ (point b v).1)
    refine (mean_le fun v ↦ (point b v).2).trans ?_
    rw [mean_add (fun _ ↦ base b) (loss b), mean_const size]
    exact add_le_add le_rfl (exchange hw n (G b) (R b) (self b) (packed b))
  rw [mean_diff trial]
  have err : |diff avg - diff base| ≤ bound := by
    rw [diff, diff, abs_sub_le_iff]
    exact ⟨by linarith only [(interval true).2, (interval false).1],
      by linarith only [(interval false).2, (interval true).1]⟩
  exact ENNReal.ofReal_le_ofReal err

open Classical in
theorem delta :
    ENNReal.ofReal |(mean fun v ↦ diff fun b ↦ mean fun x ↦ if B v b x then (1 : ℝ) else 0) -
      (diff fun b ↦ mean fun x ↦ if A b x then (1 : ℝ) else 0)| ≤
      ENNReal.ofReal ((L : ℝ) / ((n : ℝ) + 1)) + ENNReal.ofReal ((L : ℝ) / ((n : ℝ) + 1)) :=
  (delta_single hw G R A B self packed sub extra).trans (le_add_right le_rfl)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
