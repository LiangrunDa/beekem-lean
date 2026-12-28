module

public import Scratch.BeeKEMPPT.Research.fresh_machine.RawBits

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {V E J : Type} [DecidableEq E] [Fintype J] {n : ℕ}
    (src dst : E → V) (s : Finset E)

def uses (a : J → Finset E) (e : E) : ℝ := ∑ j, if e ∈ a j then (1:ℝ) else 0

theorem share_path (f : V → ℝ) (t : J → V) (a : J → Finset E) (u : E → ℝ)
    (paths : ∀ j, a j ⊆ s ∧ ∃ v, f v = 0 ∧ Trail src dst (a j) v (t j))
    (bound : ∀ e ∈ s, uses a e ≤ u e) :
    ∑ j, f (t j) ≤ ∑ e ∈ s, u e * max (f (dst e)-f (src e)) 0 := by
  let d := fun e ↦ max (f (dst e)-f (src e)) 0
  have k (j : J) : f (t j) ≤ ∑ e ∈ s, (if e ∈ a j then (1:ℝ) else 0) * d e := by
    obtain ⟨sub,v,z,h⟩ := paths j
    have p := trail_le src dst f h
    have fl : s.filter (fun e ↦ e ∈ a j) = a j := by
      ext e
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun he ↦ sub he)
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,fl]
    simpa only [z,zero_add] using p
  refine (sum_le_sum (s := univ) (fun j _ ↦ k j)).trans ?_
  rw [sum_comm]
  refine sum_le_sum ?_
  intro e he
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (bound e he) (le_max_right _ _)

variable (t : ℕ → J → V) (a : ℕ → J → Finset E) (u : E → ℝ)
    (gate : V → Gate n) (L : E → PairLaw n)

def Cost (s : Finset E) (u : E → ℝ) (L : E → PairLaw n) :=
  ∑ e ∈ s, u e * paid (L e)

theorem share_budget
    (paths : ∀ i, i < n → ∀ j, a i j ⊆ s ∧
      ∃ v, gain (gate v) i = 0 ∧ Trail src dst (a i j) v (t i j))
    (bound : ∀ i, i < n → ∀ e ∈ s, uses (a i) e ≤ u e)
    (nn : ∀ e ∈ s, 0 ≤ u e)
    (link : ∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) :
    ∑ i ∈ range n, ∑ j, gain (gate (t i j)) i ≤ Cost s u L := by
  have d := sum_le_sum (s := range n) (fun i hi ↦
    share_path src dst s (fun v ↦ gain (gate v) i) (t i) (a i) u
      (paths i (mem_range.mp hi)) (bound i (mem_range.mp hi)))
  refine d.trans ?_
  rw [sum_comm,Cost]
  apply sum_le_sum
  intro e he
  rw [← mul_sum, ← (link e he).1, ← (link e he).2]
  exact mul_le_mul_of_nonneg_left (capacity_exact (L e)) (nn e he)

theorem raw_circuit (w : Mass n) (r : ℕ)
    (leaf : ∀ p : Path, p.length = n → w.val p ≤ ((2:ℝ)^r / 2^n)*w.val [])
    {ε : ℝ} (he : 0 ≤ ε) (hs : ∀ i, i < n → ∀ p : Path, p.length = i →
      Score w (fun j ↦ gate (t i j)) ε p)
    (paths : ∀ i, i < n → ∀ j, a i j ⊆ s ∧
      ∃ v, gain (gate v) i = 0 ∧ Trail src dst (a i j) v (t i j))
    (bound : ∀ i, i < n → ∀ e ∈ s, uses (a i) e ≤ u e)
    (nn : ∀ e ∈ s, 0 ≤ u e)
    (link : ∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) :
    ((Fintype.card J:ℝ)*ε^2) * ((n:ℝ)/2-r*log 2) * w.val [] ≤ Cost s u L :=
  (terminal_bound w r leaf (fun i j ↦ gate (t i j)) he hs).trans
    (share_budget src dst s t a u gate L paths bound nn link)

theorem full_cube (w : Mass n)
    (leaf : ∀ p : Path, p.length = n → w.val p ≤ (1/2^n)*w.val [])
    (root : w.val [] = 1)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ∀ i, i < n → ∀ p : Path, p.length = i →
      Score w (fun j ↦ gate (t i j)) ε p)
    (paths : ∀ i, i < n → ∀ j, a i j ⊆ s ∧
      ∃ v, gain (gate v) i = 0 ∧ Trail src dst (a i j) v (t i j))
    (bound : ∀ i, i < n → ∀ e ∈ s, uses (a i) e ≤ u e)
    (nn : ∀ e ∈ s, 0 ≤ u e)
    (link : ∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) :
    (Fintype.card J:ℝ)*ε^2*((n:ℝ)/2) ≤ ∑ e ∈ s, u e*forward (L e) [] := by
  have h := raw_circuit src dst s t a u gate L w 0 (by simpa using leaf)
    he hs paths bound nn link
  rw [root,Nat.cast_zero,zero_mul,sub_zero,mul_one] at h
  exact h.trans (sum_le_sum fun e he' ↦ mul_le_mul_of_nonneg_left
    (sub_le_self _ (layer_nn _ n (forward_nn (L e)))) (nn e he'))

end
end BeeKEM.GateFlow
