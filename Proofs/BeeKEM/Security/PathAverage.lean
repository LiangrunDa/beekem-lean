module

public import Proofs.BeeKEM.Security.BatchLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open Finset Averaging

variable {A B : Type} {h : Nat}

def plan (F : Bool → Fin h → A) : Averaging.Plan A := fun _ ↦
  ⟨fun j ↦ if hj : j < h then .run (F true ⟨j, hj⟩) false else .idle,
   fun j ↦ if hj : j < h then .run (F false ⟨j, hj⟩) true else .idle⟩

noncomputable def avg (G : A → Bool → ℝ) (F : Bool → Fin h → A) :=
  uniform G 1 h (fun _ ↦ h) (plan F)

noncomputable def diff (p : Bool → ℝ) : ℝ := p true - p false

theorem avg_signed (G : A → Bool → ℝ) (F : Bool → Fin h → A) :
    2 * (h : ℝ) * diff (avg G F) =
      (∑ i ∈ range h, delta G ((plan F 0).forward i)) +
        ∑ i ∈ range h, delta G ((plan F 0).backward i) := by
  have e := uniform_signed G 1 h (fun _ ↦ h) (plan F)
  simpa only [avg, diff, Nat.cast_one, mul_one, sum_range_one, Row.sum _ _ (le_refl h)] using e

theorem telescope (H : A → Bool → ℝ) (C : B → Bool → ℝ)
    (F : Bool → Fin h → A) (G : Bool → Fin h → B) (p : Nat → Bool → ℝ)
    (step : ∀ b i, p i.val b - p (i.val+1) b = diff (H (F b i)) + diff (C (G b i))) :
    diff (p 0) = 2 * (h : ℝ) * (diff (avg H F) + diff (avg C G)) + diff (p h) := by
  rw [mul_add, avg_signed, avg_signed, add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
  have fw : (∑ i ∈ range h, (delta H ((plan F 0).forward i) +
      delta C ((plan G 0).forward i))) = p 0 true - p h true := by
    rw [← sum_range_sub' (fun i ↦ p i true) h]
    refine sum_congr rfl fun j hj ↦ ?_
    simpa [plan, mem_range.mp hj, delta, prob, Hybrid.output, diff] using
      (step true ⟨j, mem_range.mp hj⟩).symm
  have bw : (∑ i ∈ range h, (delta H ((plan F 0).backward i) +
      delta C ((plan G 0).backward i))) = p h false - p 0 false := by
    rw [← sum_range_sub (fun i ↦ p i false) h]
    refine sum_congr rfl fun j hj ↦ ?_
    have e := step false ⟨j, mem_range.mp hj⟩
    simp only [diff] at e
    simp [plan, mem_range.mp hj, delta, prob, Hybrid.output]
    linear_combination e
  rw [fw, bw, diff, diff]
  ring

end Proofs.BeeKEM.Security.Batch.Path
