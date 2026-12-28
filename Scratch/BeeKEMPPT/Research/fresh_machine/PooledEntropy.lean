module

public import Scratch.BeeKEMPPT.Research.fresh_machine.AnchorRows

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real Function

noncomputable section

variable {A E X : Type} [Fintype X] [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Nonempty E]

def withValue (g : X → A) (k : X → E) (x : X) := (g x, k x)

def fitted (m : X → ℝ) (g : X → A) (k : X → E) (z : A × E) : ℝ :=
  if projectMass m g z.1 = 0 then 1 / Fintype.card E
  else projectMass m (withValue g k) z / projectMass m g z.1

omit [Fintype A] [Nonempty E] in
theorem withValue_sum (m : X → ℝ) (g : X → A) (k : X → E) (a : A) :
    ∑ e, projectMass m (withValue g k) (a,e) = projectMass m g a := by
  unfold projectMass
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : g x = a <;> simp [withValue,h]

omit [Fintype A] in
theorem fitted_sum (m : X → ℝ) (g : X → A) (k : X → E) (a : A) :
    ∑ e, fitted m g k (a,e) = 1 := by
  by_cases h : projectMass m g a = 0
  · simp [fitted,h]
  · simp only [fitted,ite_eq_right h,div_eq_mul_inv,← sum_mul,withValue_sum]
    exact mul_inv_cancel₀ h

omit [Fintype A] [Nonempty E] in
theorem fitted_nn (m : X → ℝ) (g : X → A) (k : X → E) (nn : ∀ x, 0 ≤ m x) (z : A × E) :
    0 ≤ fitted m g k z := by
  unfold fitted
  split
  · positivity
  · exact div_nonneg (project_nn _ _ nn _) (project_nn _ _ nn _)

omit [Fintype A] [Nonempty E] in
theorem fitted_pos (m : X → ℝ) (g : X → A) (k : X → E) (nn : ∀ x, 0 ≤ m x)
    {x : X} (hx : 0 < m x) :
    0 < fitted m g k (withValue g k x) ∧
    log (fitted m g k (withValue g k x)) =
      log (projectMass m (withValue g k) (withValue g k x)) - log (projectMass m g (g x)) := by
  have a := hx.trans_le (atom_le m g nn x)
  have b := hx.trans_le (atom_le m (withValue g k) nn x)
  simp only [fitted,show (withValue g k x).1 = g x from rfl,ite_eq_right a.ne']
  exact ⟨div_pos b a,log_div b.ne' a.ne'⟩

def conditionalCost (m : X → ℝ) (g : X → A) (k : X → E) :=
  lawEntropy (projectMass m (withValue g k)) - lawEntropy (projectMass m g)

omit [Nonempty E] in
theorem fitted_log (m : X → ℝ) (g : X → A) (k : X → E) (nn : ∀ x, 0 ≤ m x) :
    meanOf m (fun x ↦ log (fitted m g k (withValue g k x))) =
      -conditionalCost m g k := by
  have e : meanOf m (fun x ↦ log (fitted m g k (withValue g k x))) =
      meanOf m ((fun a ↦ log (projectMass m (withValue g k) a)) ∘ withValue g k) -
      meanOf m ((fun a ↦ log (projectMass m g a)) ∘ g) := by
    unfold meanOf
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases (nn x).eq_or_lt with h|h
    · simp [← h]
    · exact (congrArg (m x * ·) (fitted_pos _ _ _ nn h).2).trans (mul_sub _ _ _)
  rw [e,mean_project,mean_project]
  unfold conditionalCost lawEntropy xlog meanOf
  simp only [neg_sub]
  ring

end
end BeeKEM.GateFlow
