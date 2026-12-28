module

public import Proofs.BeeKEM.Security.PhaseJoin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

open Batch.Path

def enable {X : Type} (test : Bool) (D : Bool → Bool → X) (p b : Bool) : X :=
  D p (if p then test && b else b)

def filtered {X : Type} {Q : Nat} (test : Bool) (D : Bool → Fin Q → Bool → X)
    (p : Bool) (j : Fin Q) (b : Bool) : X :=
  enable test (fun t ↦ D t j) p b

theorem Bounds.off {a t c r u : ℝ} (h : Bounds a t c r u) :
    Bounds a t 0 r r := by
  refine ⟨h.small, (abs_sub_le_iff.mp h.small).2, ?_⟩
  simpa only [add_zero] using (abs_sub_le_iff.mp h.small).1

variable {W : Type} [MeasurableSpace W]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable {Q B N h : Nat} {a r u : ℝ} (S : Sources P W)

theorem raw_filter (D : Bool → Raw.Cells P W n h N (B*Q)) (test : Bool)
    (ok : Bounds a (2 * (B : ℝ) * Q * h * rawDelta S (D false))
      (2 * (B : ℝ) * Q * h * rawDelta S (D true)) r u) :
    Bounds a (2 * (B : ℝ) * Q * h * rawDelta S (filtered test D false))
      (2 * (B : ℝ) * Q * h * rawDelta S (filtered test D true)) r (if test then u else r) := by
  cases test
  · have eq : 2 * (B : ℝ) * Q * h * rawDelta S (filtered false D true) = 0 := by
      rw [mul_assoc (2 : ℝ) B Q, ← Nat.cast_mul]
      simp only [rawDelta, Raw.testH, Raw.testE, Raw.nike, Raw.se, Raw.compile_signed,
        Raw.testOut, Raw.output, mul_add, filtered, enable, Bool.false_and, ite_true, sub_self, Finset.sum_const_zero, add_zero]
    rw [eq]
    exact ok.off
  · exact ok

theorem flex_filter (D : Bool → Flex.Cells P W n h N (B*Q)) (test : Bool)
    (ok : Bounds a (2 * (B : ℝ) * Q * h * flexDelta S (D false))
      (2 * (B : ℝ) * Q * h * flexDelta S (D true)) r u) :
    Bounds a (2 * (B : ℝ) * Q * h * flexDelta S (filtered test D false))
      (2 * (B : ℝ) * Q * h * flexDelta S (filtered test D true)) r (if test then u else r) := by
  cases test
  · have eq : 2 * (B : ℝ) * Q * h * flexDelta S (filtered false D true) = 0 := by
      rw [mul_assoc (2 : ℝ) B Q, ← Nat.cast_mul]
      simp only [flexDelta, Flex.testH, Flex.testE, Flex.nike, Flex.se, Flex.compile_signed,
        mul_add, filtered, enable, Bool.false_and, ite_true, sub_self, Finset.sum_const_zero, add_zero]
    rw [eq]
    exact ok.off
  · exact ok

end Proofs.BeeKEM.Security.Live.Phase
