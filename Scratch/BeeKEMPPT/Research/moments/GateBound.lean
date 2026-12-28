import Scratch.BeeKEMPPT.Research.moments.GateCapacity
import Scratch.BeeKEMPPT.Research.moments.GateSimulation

/-! The weighted gate capacity result from GATE_CAPACITY.md, in natural logs. -/

namespace GateSimulation

open BeeKEM.GateFlow Finset

variable {n : ℕ} {G A : Type*} [Fintype G] [DecidableEq G] [Fintype A]

/-- Either charge the entire observation at a source or give a substochastic
simulation from other observations. All rules refer to the same prefix masses. -/
def Rule (gate : G → Gate n) (u : G) (w : G → ℝ) (r : Gate n) : Prop :=
  ((∀ k, w k = 0) ∧ r = gate u) ∨
  ∃ a b c : G × Bool → ℝ, (∑ k, w k = 1) ∧ (∀ j, a j + b j + c j = w j.1) ∧
    (∀ j, 0 ≤ a j) ∧ (∀ j, 0 ≤ b j) ∧ (∀ j, 0 ≤ c j) ∧
    (∀ p, (gate u).1.val p = r.1.val p + ∑ j, (symbol gate j).val p * a j) ∧
    (∀ p, (gate u).2.val p = r.2.val p + ∑ j, (symbol gate j).val p * b j) ∧
    (∀ p, (plus r.1 r.2).val p = ∑ j, (symbol gate j).val p * c j)

omit [DecidableEq G] in
theorem rule_step (gate : G → Gate n) (W : Mass n)
    (common : ∀ k, plus (gate k).1 (gate k).2 = W)
    (u : G) (w : G → ℝ) (r : Gate n) (h : Rule gate u w r)
    {i : ℕ} (hi : i < n) :
    gain (gate u) i ≤ (∑ k, w k * gain (gate k) i) + gain r i := by
  rcases h with ⟨hw, rfl⟩ | ⟨a, b, c, hw, hs, ha, hb, hc, h₀, h₁, h₂⟩
  · simp [hw]
  · exact simulate gate w a b c hw hs ha hb hc (gate u) r
      (fun k ↦ (common k).trans (common u).symm) h₀ h₁ h₂ hi

/-- A coset volume bound with fractional routes, shared observations, and
only the entropy drop of the unassigned mass charged to each rule. -/
theorem weighted_circuit (W : Mass n) (gate : G → Gate n) (src : A → G)
    (mix : A → G → ℝ) (residual : A → Gate n) (out : ℕ → G)
    (w : Fin n → A → ℝ) (upper : A → ℝ) (r : ℕ)
    (common : ∀ k, plus (gate k).1 (gate k).2 = W)
    (rules : ∀ a, Rule gate (src a) (mix a) (residual a))
    (hw : ∀ i a, 0 ≤ w i a)
    (flow : ∀ (i : Fin n) g, (∑ a, if src a = g then w i a else 0) =
        (if out i = g then 1 else 0) + ∑ a, w i a * mix a g)
    (hu : ∀ a, 0 ≤ upper a) (hload : ∀ i a, w i a ≤ upper a)
    (leaf : ∀ p : Path, p.length = n → W.val p ≤ ((2:ℝ)^r / 2^n)*W.val [])
    (reads : ∀ i, i < n → Reports W (gate (out i)) i) :
    ((n:ℝ)-r) * Real.log 2 * W.val [] ≤
       ∑ a, upper a * (entropy (residual a) [] - layer (entropy (residual a)) n) := by
  refine (coset_volume W r leaf (fun i ↦ gate (out i)) reads).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine GateCapacity.shared src mix w (fun i g ↦ gain (gate g) i)
    (fun i a ↦ gain (residual a) i) (fun i ↦ out i) _ upper hw flow
    (fun i a ↦ rule_step gate W common _ _ _ (rules a) i.isLt)
    (fun i a ↦ gain_nn (residual a) i.isLt) ?_ hu hload
  intro a
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ gain (residual a) i)]
  exact (sum_drop (entropy (residual a)) n).le

end GateSimulation
