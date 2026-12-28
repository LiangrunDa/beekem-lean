module

public import Proofs.BeeKEM.Security.SelectLevelsShareSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type} [Fintype I] (μ : Weights X) (p : X → Prop) (f : X → I)

def partMass (i : I) := μ.value (fun x ↦ p x ∧ f x = i)

noncomputable def together := ∑ i, (μ.partMass p f i)^2

omit [Fintype I] in
theorem sum_partMass (S : Finset I) :
    ∑ i ∈ S, μ.partMass p f i = μ.value (fun x ↦ p x ∧ f x ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i S no ih =>
    rw [sum_insert no,ih,μ.split (fun x ↦ p x ∧ f x ∈ insert i S) (fun x ↦ f x = i)]
    apply congrArg₂ (· + ·)
    · exact congrArg μ.value (funext fun x ↦ propext
        ⟨fun h ↦ ⟨⟨h.1,mem_insert.mpr (.inl h.2)⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩)
    exact congrArg μ.value (funext fun x ↦ propext
      ⟨fun h ↦ ⟨⟨h.1,mem_insert_of_mem h.2⟩,fun eq ↦ no (eq ▸ h.2)⟩,
        fun h ↦ ⟨h.1.1,(mem_insert.mp h.1.2).resolve_left h.2⟩⟩)

theorem square_le (i : I) : (μ.partMass p f i)^2 ≤ μ.together p f :=
  single_le_sum (f := fun j ↦ (μ.partMass p f j)^2) (fun _ _ ↦ bot_le) (mem_univ i)

theorem together_le {u : ℝ≥0∞} (bound : ∀ i, μ.partMass p f i ≤ u) :
    μ.together p f ≤ u * μ.value p := by
  calc
    _ ≤ ∑ i, u * μ.partMass p f i :=
      sum_le_sum fun i _ ↦ by rw [sq]; exact mul_le_mul_left (bound i) _
    _ = _ := by rw [← Finset.mul_sum,sum_partMass]; simp

theorem twice {u : ℝ≥0∞} (bound : ∀ i, μ.partMass p f i ≤ u) :
    μ.together p f ≤ u + u :=
  (μ.together_le p f bound).trans ((mul_le_mul_right (μ.bound p) _).trans_eq (mul_two _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights
