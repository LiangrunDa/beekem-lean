module

public import Proofs.BeeKEM.Security.Family

@[expose] public section

namespace Proofs.BeeKEM.Security

open scoped ENNReal

def Accuracy (d : Nat) (p : Nat → Nat → ℝ≥0∞) : Prop :=
  ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → (z : ℝ≥0∞) ^ d * p z k ≤ 1

variable {p q r : Nat → Nat → ℝ≥0∞} {d a : Nat}

theorem UniformSmall.accuracy (small : UniformSmall p) (d : Nat) : Accuracy d p := by
  obtain ⟨ε,negl,bound⟩ := small
  obtain ⟨l,le⟩ := negl d
  exact ⟨l, fun z hz k hk ↦ (mul_le_mul_right (bound z k hk) _).trans (le z hz)⟩

theorem UniformSmall.iff_accuracy : UniformSmall p ↔ ∀ d, Accuracy d p := by
  refine ⟨accuracy,fun h ↦ iff_schedules.mpr fun t ht d ↦ ?_⟩
  obtain ⟨l,le⟩ := h d
  exact ⟨l, fun z hz ↦ le z hz (t z) (ht z)⟩

namespace Accuracy

theorem mono (s : Accuracy d q) (le : ∀ z k, 1 ≤ k → p z k ≤ q z k) :
    Accuracy d p := by
  obtain ⟨l,h⟩ := s
  exact ⟨l,fun z hz k hk ↦ (mul_le_mul_right (le z k hk) _).trans (h z hz k hk)⟩

theorem half (s : Accuracy (d+1) p) :
    ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → (z : ℝ≥0∞)^d * p z k ≤ 1/2 := by
  obtain ⟨l,h⟩ := s
  refine ⟨max 2 l, ?_⟩
  intro z hz k hk
  obtain ⟨two,late⟩ := max_le_iff.mp hz
  apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inl ENNReal.ofNat_ne_top)).mpr
  refine (mul_le_mul_right (show (2 : ℝ≥0∞) ≤ z by exact_mod_cast two) _).trans ?_
  rw [mul_right_comm,← pow_succ]
  exact h z late k hk

theorem add (s : Accuracy (d+1) p) (t : Accuracy (d+1) q) :
    Accuracy d (fun z k ↦ p z k + q z k) := by
  obtain ⟨l,h⟩ := s.half
  obtain ⟨u,g⟩ := t.half
  refine ⟨max l u, ?_⟩
  intro z hz k hk
  obtain ⟨x,y⟩ := max_le_iff.mp hz
  rw [mul_add]
  exact (add_le_add (h z x k hk) (g z y k hk)).trans_eq (ENNReal.add_halves _)

theorem scale {f : Nat → Nat} (s : Accuracy (d+a) p) {l : Nat}
    (poly : ∀ z ≥ l, f z ≤ z^a) :
    Accuracy d (fun z k ↦ f z * p z k) := by
  obtain ⟨u,h⟩ := s
  refine ⟨max l u, ?_⟩
  intro z hz k hk
  obtain ⟨x,y⟩ := max_le_iff.mp hz
  have le : (f z : ℝ≥0∞) ≤ z^a := by exact_mod_cast poly z x
  refine (mul_le_mul_right (mul_le_mul_left le _) _).trans ?_
  rw [← mul_assoc,← pow_add]
  exact h z y k hk

end Accuracy

theorem UniformSmall.by_approximation
    (ok : ∀ d, ∃ q r : Nat → Nat → ℝ≥0∞, Accuracy d q ∧ UniformSmall r ∧
      ∀ z k, 1 ≤ k → p z k ≤ q z k + r z k) : UniformSmall p := by
  refine iff_accuracy.mpr fun d ↦ ?_
  obtain ⟨_,_,s,t,le⟩ := ok (d+1)
  exact (s.add (t.accuracy (d+1))).mono le

end Proofs.BeeKEM.Security
