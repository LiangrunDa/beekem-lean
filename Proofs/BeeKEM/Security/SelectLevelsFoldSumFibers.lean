module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteAll
public import Proofs.BeeKEM.Security.RetryDecay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Concentration.Weights

variable {X I J : Type} {B n : Nat}

variable (μ : Weights X) (p : X → Prop)

theorem group [DecidableEq I] (f : X → I) (s : Finset I) :
    (∑ a ∈ s, μ.value (fun x ↦ p x ∧ f x = a)) = μ.value (fun x ↦ p x ∧ f x ∈ s) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert a s fresh ih =>
    rw [sum_insert fresh,ih,μ.split (fun x ↦ p x ∧ f x ∈ insert a s) (fun x ↦ f x = a)]
    congr 2
    · funext x
      apply propext
      rw [mem_insert]
      tauto
    funext x
    apply propext
    rw [mem_insert]
    have diff (yes : f x ∈ s) : f x ≠ a := by
      rintro eq
      exact fresh (eq ▸ yes)
    tauto

theorem fibers [Fintype I] (f : X → I) :
    μ.value p = ∑ a, μ.value (fun x ↦ p x ∧ f x = a) := by
  classical
  simpa only [mem_univ,and_true] using (μ.group p f univ).symm

theorem along [Fintype I] (f : X → I) (g : I → Prop) [DecidablePred g] :
    μ.value (fun x ↦ p x ∧ g (f x)) =
      ∑ a, if g a then μ.value (fun x ↦ p x ∧ f x = a) else 0 := by
  classical
  rw [← sum_filter,group]
  simp only [mem_filter,mem_univ,true_and]

theorem count_sum [Fintype I] [DecidableEq I] (f : X → Finset I) :
    (∑ a, μ.value (fun x ↦ p x ∧ a ∈ f x)) =
      ∑ s : Finset I, (s.card : ℝ≥0∞) * μ.value (fun x ↦ p x ∧ f x = s) := by
  classical
  have eq (a : I) := μ.along p f (fun s ↦ a ∈ s)
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  simp [nsmul_eq_mul]

end Concentration.Weights

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
