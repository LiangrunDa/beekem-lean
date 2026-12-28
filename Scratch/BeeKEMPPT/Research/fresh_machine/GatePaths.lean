module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateVolume

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {V E : Type} [DecidableEq E] {n : ℕ} (src dst : E → V)

inductive Trail : Finset E → V → V → Prop where
  | nil (v : V) : Trail ∅ v v
  | push {s : Finset E} {u : V} (e : E) (he : e ∉ s) (h : Trail s u (src e)) :
      Trail (insert e s) u (dst e)

theorem trail_le (f : V → ℝ) {s : Finset E} {u v : V} (h : Trail src dst s u v) :
    f v ≤ f u + ∑ e ∈ s, max (f (dst e) - f (src e)) 0 := by
  induction h with
  | nil u => simp
  | @push s u e he _ ih =>
    rw [sum_insert he]
    linarith [le_max_left (f (dst e)-f (src e)) 0]

theorem connected_le (f : V → ℝ) (s : Finset E) {u v : V}
    (h : ∃ a ⊆ s, Trail src dst a u v) :
    f v ≤ f u + ∑ e ∈ s, max (f (dst e) - f (src e)) 0 := by
  obtain ⟨a,ha,hp⟩ := h
  exact (trail_le src dst f hp).trans
    (add_le_add_right (sum_le_sum_of_subset_of_nonneg ha fun _ _ _ ↦ le_max_right _ _) _)

theorem path_budget (s : Finset E) (f : ℕ → V → ℝ) (t : ℕ → V) (b : E → ℝ)
    (paths : ∀ i, i < n → ∃ u, f i u = 0 ∧ ∃ a ⊆ s, Trail src dst a u (t i))
    (costs : ∀ e ∈ s, ∑ i ∈ range n, max (f i (dst e) - f i (src e)) 0 ≤ b e) :
    ∑ i ∈ range n, f i (t i) ≤ ∑ e ∈ s, b e := by
  have h (i : ℕ) (hi : i ∈ range n) :
      f i (t i) ≤ ∑ e ∈ s, max (f i (dst e) - f i (src e)) 0 := by
    obtain ⟨u,eq,k⟩ := paths i (mem_range.mp hi)
    simpa only [eq,zero_add] using connected_le src dst (f i) s k
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  exact sum_le_sum costs

def paid (L : PairLaw n) :=
  forward L [] - layer (forward L) n

variable (s : Finset E) (t : ℕ → V) (W : Mass n) (gate : V → Gate n) (L : E → PairLaw n)

theorem many_paths
    (paths : ∀ i, i < n → ∃ u, gain (gate u) i = 0 ∧ ∃ a ⊆ s, Trail src dst a u (t i))
    (link : ∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) :
    ∑ i ∈ range n, gain (gate (t i)) i ≤ ∑ e ∈ s, paid (L e) := by
  apply path_budget src dst s (fun i v ↦ gain (gate v) i) t _ paths
  intro e he
  rw [← (link e he).1, ← (link e he).2]
  exact capacity_exact (L e)

theorem circuit_bound (r : ℕ)
    (leaf : ∀ p : Path, p.length = n → W.val p ≤ ((2:ℝ)^r / 2^n)*W.val [])
    (reads : ∀ i, i < n → Reports W (gate (t i)) i)
    (paths : ∀ i, i < n → ∃ u, gain (gate u) i = 0 ∧ ∃ a ⊆ s, Trail src dst a u (t i))
    (link : ∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) :
    ((n:ℝ)-r) * log 2 * W.val [] ≤ ∑ e ∈ s, paid (L e) :=
  (coset_volume W r leaf (fun i ↦ gate (t i)) reads).trans
    (many_paths src dst s t gate L paths link)

theorem edge_bound (r : ℕ)
    (leaf : ∀ p : Path, p.length = n → W.val p ≤ ((2:ℝ)^r / 2^n)*W.val [])
    (reads : ∀ i, i < n → Reports W (gate (t i)) i)
    (paths : ∀ i, i < n → ∃ u, gain (gate u) i = 0 ∧ ∃ a ⊆ s, Trail src dst a u (t i))
    (link : ∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) :
    ((n:ℝ)-r) * log 2 * W.val [] ≤ ∑ e ∈ s, forward (L e) [] := by
  refine (circuit_bound src dst s t W gate L r leaf reads paths link).trans ?_
  exact sum_le_sum fun e _ ↦ sub_le_self _ (layer_nn _ n (forward_nn (L e)))

end
end BeeKEM.GateFlow
