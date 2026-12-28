module

public import Proofs.BeeKEM.Probability
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Proofs.BeeKEM

open scoped ENNReal

namespace Negligible

variable {p q : Nat → ℝ≥0∞}

theorem mono (hq : Negligible q) (bound : ∀ z, p z ≤ q z) : Negligible p := by
  intro d
  obtain ⟨i, hi⟩ := hq d
  exact ⟨i, fun z hz ↦ (mul_le_mul_right (bound z) _).trans (hi z hz)⟩

theorem zero : Negligible (fun _ ↦ 0) :=
  fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩

private theorem half (hp : Negligible p) (d : Nat) :
    ∃ i : Nat, ∀ z ≥ i, (z : ℝ≥0∞) ^ d * p z ≤ 1 / 2 := by
  obtain ⟨i, hi⟩ := hp (d+1)
  refine ⟨max 2 i, fun z hz ↦ ?_⟩
  obtain ⟨hz₂, hzᵢ⟩ := max_le_iff.mp hz
  apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inl ENNReal.ofNat_ne_top)).mpr
  calc
    (z : ℝ≥0∞) ^ d * p z * 2 ≤ (z : ℝ≥0∞) ^ d * p z * z :=
      mul_le_mul_right (by exact_mod_cast hz₂) _
    _ = (z : ℝ≥0∞) ^ (d+1) * p z := by rw [pow_succ, mul_right_comm]
    _ ≤ 1 := hi z hzᵢ

theorem add (hp : Negligible p) (hq : Negligible q) :
    Negligible (fun z ↦ p z + q z) := by
  intro d
  obtain ⟨i, hi⟩ := hp.half d
  obtain ⟨j, hj⟩ := hq.half d
  refine ⟨max i j, fun z hz ↦ ?_⟩
  obtain ⟨hzi, hzj⟩ := max_le_iff.mp hz
  rw [mul_add]
  exact (add_le_add (hi z hzi) (hj z hzj)).trans_eq (ENNReal.add_halves 1)

theorem sum_finset {ι : Type*} {p : ι → Nat → ℝ≥0∞} (s : Finset ι)
    (h : ∀ i ∈ s, Negligible (p i)) :
    Negligible (fun z ↦ ∑ i ∈ s, p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Negligible

def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c n₀ : Nat, ∀ n ≥ n₀, f n ≤ n ^ c

namespace PolyBound

variable {m c n : Nat → Nat}

theorem const (k : Nat) : PolyBound (fun _ ↦ k) :=
  ⟨1, k, fun z hz ↦ by simpa using hz⟩

theorem mul (hm : PolyBound m) (hn : PolyBound n) :
    PolyBound (fun z ↦ m z * n z) := by
  obtain ⟨a, i, hi⟩ := hm
  obtain ⟨b, j, hj⟩ := hn
  refine ⟨a+b, max i j, fun z hz ↦ ?_⟩
  obtain ⟨hzi, hzj⟩ := max_le_iff.mp hz
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (hi z hzi) (hj z hzj)

theorem add (hm : PolyBound m) (hn : PolyBound n) :
    PolyBound (fun z ↦ m z + n z) := by
  obtain ⟨a, i, hi⟩ := hm
  obtain ⟨b, j, hj⟩ := hn
  refine ⟨max a b + 1, max 2 (max i j), fun z hz ↦ ?_⟩
  obtain ⟨hz₂, hij⟩ := max_le_iff.mp hz
  obtain ⟨hzi, hzj⟩ := max_le_iff.mp hij
  have pos : 0 < z := by omega
  have hm := (hi z hzi).trans (Nat.pow_le_pow_right pos (le_max_left a b))
  have hn := (hj z hzj).trans (Nat.pow_le_pow_right pos (le_max_right a b))
  rw [Nat.pow_succ]
  exact (Nat.add_le_add hm hn).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hz₂)

theorem clog_two (hn : PolyBound n) : PolyBound (fun z ↦ Nat.clog 2 (n z)) := by
  obtain ⟨b, j, hj⟩ := hn
  exact ⟨b, j, fun z hz ↦ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (hj z hz)⟩

theorem ki_factor (hc : PolyBound c) (hn : PolyBound n) :
    PolyBound (fun z ↦ 2 * c z * Nat.clog 2 (n z + 2)) :=
  ((const 2).mul hc).mul (hn.add (const 2)).clog_two

theorem failure_factor (hm : PolyBound m) (hn : PolyBound n) :
    PolyBound (fun z ↦ m z * (2 * n z + 1)) :=
  hm.mul (((const 2).mul hn).add (const 1))

end PolyBound

theorem Negligible.mul_poly {p : Nat → ℝ≥0∞} {q : Nat → Nat}
    (hp : Negligible p) (hq : PolyBound q) :
    Negligible (fun z ↦ q z * p z) :=
  negligible_of_polynomial (fun _ ↦ le_rfl) hq hp

end Proofs.BeeKEM
