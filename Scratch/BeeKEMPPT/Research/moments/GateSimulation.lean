import Scratch.BeeKEMPPT.Research.fresh_machine.GateVolume

/-! Substochastic simulation of a binary observation with a residual channel.
This uses the binary entropy and prefix definitions of BeeKEM.GateFlow. -/

namespace GateSimulation

open BeeKEM.GateFlow Finset

noncomputable section

variable {n : ℕ}

theorem gain_branch (g : Gate n) {i : ℕ} (hi : i < n) :
    gain g i + (layer (branch g.1) i + layer (branch g.2) i) =
      layer (branch (plus g.1 g.2)) i := by
  have eq : (fun p ↦ entropy g p + (total g.1 p + total g.2 p)) =
      total (plus g.1 g.2) := by
    funext p
    simp only [total, entropy, cost, plus]
    ring
  have h := congrArg (fun f ↦ drop f i) eq
  simpa only [drop_add, charge _ hi, gain] using h

variable {K : Type*} [Fintype K]

private theorem sum_cost (x y : K → ℝ) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) :
    ∑ k, cost (x k) (y k) ≤ cost (∑ k, x k) (∑ k, y k) := by
  classical
  induction (univ : Finset K) using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [sum_insert hk]
    exact (add_le_add le_rfl ih).trans (superadd (hx k) (hy k)
      (sum_nonneg fun j _ ↦ hx j) (sum_nonneg fun j _ ↦ hy j))

private theorem weighted_branch (M : K → Mass n) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (p : Path) :
    ∑ k, a k * branch (M k) p ≤
      cost (∑ k, (M k).val (false::p) * a k) (∑ k, (M k).val (true::p) * a k) := by
  have h := sum_cost (fun k ↦ (M k).val (false::p) * a k)
    (fun k ↦ (M k).val (true::p) * a k)
    (fun k ↦ mul_nonneg ((M k).nn _) (ha k)) (fun k ↦ mul_nonneg ((M k).nn _) (ha k))
  simpa only [cost_scale, branch, mul_comm (a _) _] using h

private theorem branch_add (M : K → Mass n) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (u r : Mass n) (hu : ∀ p, u.val p = r.val p + ∑ k, (M k).val p * a k) (p : Path) :
    branch r p + ∑ k, a k * branch (M k) p ≤ branch u p := by
  refine (add_le_add le_rfl (weighted_branch M a ha p)).trans ?_
  unfold branch
  rw [hu, hu]
  exact superadd (r.nn _) (r.nn _)
    (sum_nonneg fun k _ ↦ mul_nonneg ((M k).nn _) (ha k))
    (sum_nonneg fun k _ ↦ mul_nonneg ((M k).nn _) (ha k))

/-- Summed output uncertainty dominates the weighted uncertainty of the
already observed source symbols, apart from the unnormalized residual. -/
theorem split_branch (M : K → Mass n) (a b c : K → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (g r : Gate n)
    (h₀ : ∀ p, g.1.val p = r.1.val p + ∑ k, (M k).val p * a k)
    (h₁ : ∀ p, g.2.val p = r.2.val p + ∑ k, (M k).val p * b k)
    (h₂ : ∀ p, (plus r.1 r.2).val p = ∑ k, (M k).val p * c k)
    (p : Path) :
    branch r.1 p + branch r.2 p + ∑ k, (a k + b k + c k) * branch (M k) p ≤
      branch g.1 p + branch g.2 p + branch (plus r.1 r.2) p := by
  have h₃ : ∑ k, c k * branch (M k) p ≤ branch (plus r.1 r.2) p := by
    conv_rhs => unfold branch; rw [h₂, h₂]
    exact weighted_branch M c hc p
  simp only [add_mul, sum_add_distrib]
  linarith [branch_add M a ha g.1 r.1 h₀ p, branch_add M b hb g.2 r.2 h₁ p]

private theorem layer_sum (f : K → Potential) (i : ℕ) :
    layer (fun p ↦ ∑ k, f k p) i = ∑ k, layer (f k) i := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [layer, ← sum_add_distrib]
    exact ih fun k p ↦ f k (false::p) + f k (true::p)

def symbol (G : K → Gate n) (j : K × Bool) : Mass n :=
  if j.2 then (G j.1).1 else (G j.1).2

/-- Each source h is chosen with fixed weight w h. Depending on the source
symbol, a and b give the two transferred masses and c gives the unassigned mass.
The residual gain is charged only once across all direction coordinates. -/
theorem simulate (G : K → Gate n) (w : K → ℝ) (a b c : K × Bool → ℝ)
    (hw : ∑ k, w k = 1) (hs : ∀ j, a j + b j + c j = w j.1)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, 0 ≤ c j)
    (g r : Gate n) (hG : ∀ k, plus (G k).1 (G k).2 = plus g.1 g.2)
    (h₀ : ∀ p, g.1.val p = r.1.val p + ∑ j, (symbol G j).val p * a j)
    (h₁ : ∀ p, g.2.val p = r.2.val p + ∑ j, (symbol G j).val p * b j)
    (h₂ : ∀ p, (plus r.1 r.2).val p = ∑ j, (symbol G j).val p * c j)
    {i : ℕ} (hi : i < n) :
    gain g i ≤ (∑ k, w k * gain (G k) i) + gain r i := by
  have hf : (fun p ↦ ∑ j, (a j + b j + c j) * branch (symbol G j) p) =
      fun p ↦ ∑ k, w k * (branch (G k).1 p + branch (G k).2 p) := by
    funext p
    simp only [hs, Fintype.sum_prod_type, Fintype.sum_bool, symbol, ↓reduceIte,
      Bool.false_eq_true, mul_add]
  have hL := layer_le _ _ i (fun p _ ↦ split_branch (symbol G) a b c ha hb hc g r h₀ h₁ h₂ p)
  rw [layer_add, hf] at hL
  simp only [layer_add, layer_sum, layer_scale] at hL
  have hmix (k : K) : gain (G k) i +
      (layer (branch (G k).1) i + layer (branch (G k).2) i) =
      layer (branch (plus g.1 g.2)) i := by
    rw [gain_branch (G k) hi, hG]
  have hu := congrArg (fun u : K → ℝ ↦ ∑ k, w k * u k) (funext hmix)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul] at hu
  simp only [mul_add, sum_add_distrib] at hL
  linarith [gain_branch g hi, gain_branch r hi]

/-- The residual is a genuine unnormalized observation. Its cost over all
direction coordinates is its entropy loss, bounded by its mass times log 2. -/
theorem residual_cost (r : Gate n) :
    (∑ i ∈ range n, gain r i) ≤ (r.1.val [] + r.2.val []) * Real.log 2 := by
  unfold gain
  rw [sum_drop]
  exact (sub_le_self _ (layer_nn _ n (entropy_nn r))).trans
    (ceiling (r.1.nn _) (r.2.nn _))

end

end GateSimulation
