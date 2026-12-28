module

public import Proofs.BeeKEM.Security.OracleMap

@[expose] public section

namespace Proofs.BeeKEM.Security.Averaging

open Finset

variable {B C : Type*} {H : B → Bool → ℝ} {K : C → Bool → ℝ}
    {ok : B → Prop} {q : Nat}

theorem Slot.delta_factor (v : Slot B) (f : B → C) (allow : v.Allows ok)
    (law : ∀ a, ok a → H a true - H a false = (q : ℝ) * (K (f a) true - K (f a) false)) :
    delta H v = (q : ℝ) * delta K (v.translate f) := by
  cases v with
  | idle => simp [Slot.translate]
  | run a invert =>
    have eq := law a allow
    cases invert
    · exact eq
    · simp only [delta, prob, Slot.translate, Hybrid.output, ↓reduceIte]
      rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, ← neg_sub (H a true),
        ← neg_sub (K (f a) true), mul_neg, eq]

theorem Sampler.signed_factor (s : Sampler B) (f : B → C) (allow : s.Allows ok)
    (law : ∀ a, ok a → H a true - H a false = (q : ℝ) * (K (f a) true - K (f a) false)) :
    s.prob H true - s.prob H false =
      (q : ℝ) * ((s.translate f).prob K true - (s.translate f).prob K false) := by
  simp only [Sampler.prob, uniform, translate, Row.slot_translate, ← sub_div,
    ← sum_sub_distrib, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
    Slot.delta_factor _ f (allow i (mem_range.mp hi) j (mem_range.mp hj)) law

theorem Sampler.gap_factor (s : Sampler B) (f : B → C) (allow : s.Allows ok)
    (law : ∀ a, ok a → H a true - H a false = (q : ℝ) * (K (f a) true - K (f a) false)) :
    s.gap H = (q : ℝ) * (s.translate f).gap K := by
  rw [gap, gap, signed_factor s f allow law, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

end Proofs.BeeKEM.Security.Averaging
