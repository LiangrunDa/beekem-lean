module

public import Scratch.BeeKEMPPT.Research.fresh_machine.RawPaths

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {V E J : Type} [Fintype J] (src dst : E → V) (s : Finset E)
    (start : V → Prop) (t : J → V)

def Routes (u : E → ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v, start v → f v = 0) →
    ∑ j, f (t j) ≤ ∑ e ∈ s, u e * max (f (dst e) - f (src e)) 0

theorem flow_routes (a : J → E → ℝ) (u : E → ℝ)
    (nn : ∀ j, ∀ e ∈ s, 0 ≤ a j e) (bound : ∀ e ∈ s, ∑ j, a j e ≤ u e)
    (deliver : ∀ f : V → ℝ, (∀ v, start v → f v = 0) →
      ∀ j, f (t j) = ∑ e ∈ s, a j e * (f (dst e) - f (src e))) :
    Routes src dst s start t u := by
  intro f hf
  simp_rw [deliver f hf]
  rw [sum_comm]
  refine sum_le_sum fun e he ↦ ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (sum_nonneg fun j _ ↦ nn j e he)).trans
    (mul_le_mul_of_nonneg_right (bound e he) (le_max_right _ _))

theorem path_routes [DecidableEq E] (a : J → Finset E) (u : E → ℝ)
    (paths : ∀ j, a j ⊆ s ∧ ∃ v, start v ∧ Trail src dst (a j) v (t j))
    (bound : ∀ e ∈ s, uses a e ≤ u e) :
    Routes src dst s start t u := by
  intro f hf
  refine share_path src dst s f t a u ?_ bound
  intro j
  obtain ⟨ha,v,hv,p⟩ := paths j
  exact ⟨ha,v,hf v hv,p⟩

theorem balanced_reserve (w : Mass 1) (root : w.val [] = 1)
    (lo : w.val [false] = 1/2) (hi : w.val [true] = 1/2) : reserve w [] = 1/2 := by
  rw [reserve,branch,root,lo,hi,attained (by norm_num) (by norm_num)]
  rw [show (1:ℝ)/2+1/2=1 by norm_num,div_one,one_div,log_inv]
  ring

theorem joint_drop (gate : V → Gate 1) (L : E → PairLaw 1)
    (u : E → ℝ) (w : Mass 1) (root : w.val [] = 1)
    (lo : w.val [false] = 1/2) (hi : w.val [true] = 1/2)
    {ε : ℝ} (he : 0 ≤ ε) (hs : Score w (fun j ↦ gate (t j)) ε [])
    (origin : ∀ v, start v → gain (gate v) 0 = 0)
    (flow : Routes src dst s start t u) (nn : ∀ e ∈ s, 0 ≤ u e)
    (link : ∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) :
    (Fintype.card J:ℝ)*ε^2/2 +
        ∑ e ∈ s, u e * (forward (L e) [false] + forward (L e) [true]) ≤
      ∑ e ∈ s, u e * forward (L e) [] := by
  have h := score_gain he [] (by simp) hs
  rw [balanced_reserve w root lo hi,mul_one_div] at h
  change _ ≤ ∑ j, gain (gate (t j)) 0 at h
  have q := h.trans (flow (fun v ↦ gain (gate v) 0) origin)
  rw [← le_sub_iff_add_le,← sum_sub_distrib]
  refine q.trans (sum_le_sum ?_)
  intro e he'
  rw [← mul_sub,← (link e he').1,← (link e he').2]
  exact mul_le_mul_of_nonneg_left (toll (L e) (Nat.zero_lt_succ 0)) (nn e he')

structure Roof (X A : Type*) where
  valid : X → Prop
  price : X → A → ℝ
  value : ℝ
  upper : ∀ x, valid x → ∃ a, price x a ≤ value
  lower : ∃ x, valid x ∧ ∀ a, value ≤ price x a

variable {X A : Type*} (P B C : Roof X A) (d r : ℝ)

theorem drop_roof
    (mix : ∀ x, B.valid x → ∀ y, C.valid y →
      ∃ z, P.valid z ∧ ∀ a, (B.price x a + C.price y a)/2 + d ≤ P.price z a + r) :
    (B.value + C.value)/2 + d ≤ P.value + r := by
  obtain ⟨x,hx,qx⟩ := B.lower
  obtain ⟨y,hy,qy⟩ := C.lower
  obtain ⟨z,hz,drop⟩ := mix x hx y hy
  obtain ⟨a,ha⟩ := P.upper z hz
  linarith [qx a,qy a,drop a]

theorem greedy_drop
    (mix : ∀ x, B.valid x → ∀ y, C.valid y →
      ∃ z, P.valid z ∧ ∀ a, (B.price x a + C.price y a)/2 + d ≤ P.price z a + r) :
    min B.value C.value + d ≤ P.value + r := by
  linarith [drop_roof P B C d r mix,min_le_left B.value C.value,min_le_right B.value C.value]

theorem cumulative (v c price : ℕ → ℝ) (n : ℕ) (ok : 0 ≤ v n)
    (step : ∀ i < n, v (i+1) + c i ≤ v i + price i) :
    ∑ i ∈ range n, c i ≤ v 0 + ∑ i ∈ range n, price i := by
  have h := sum_le_sum (s := range n) (fun i hi ↦ step i (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib] at h
  have eq := sum_range_sub v n
  rw [sum_sub_distrib] at eq
  linarith

end
end BeeKEM.GateFlow
