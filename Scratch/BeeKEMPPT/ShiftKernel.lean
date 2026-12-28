import Scratch.BeeKEMPPT.Research.fresh_probability.TrialTrace

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.ShiftKernel

open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Levels.Family
open scoped BigOperators NNReal ENNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 620000

section Laws

variable {I R B : Type} [Fintype I] [Fintype R] [Fintype B]

structure PairLaw (u : I → R → B) : Prop where
  one (i : I) (f : B → ℝ) : (𝔼 r, f (u i r)) = 𝔼 b, f b
  two (i j : I) (h : i ≠ j) (f g : B → ℝ) :
    (𝔼 r, f (u i r) * g (u j r)) = (𝔼 b, f b) * (𝔼 b, g b)

variable {u : I → R → B}

theorem second (law : PairLaw u) (c : I → ℝ) (f : B → ℝ) :
    (𝔼 r, (∑ i, c i * f (u i r))^2) =
      (∑ i, c i^2) * (𝔼 b, (f b)^2) +
        ((∑ i, c i)^2 - ∑ i, c i^2) * (𝔼 b, f b)^2 := by
  have cross (i j : I) :
      (𝔼 r, (c i * f (u i r)) * (c j * f (u j r))) =
       c i * c j * (𝔼 b, f b)^2 +
          if j = i then c i^2 * ((𝔼 b, (f b)^2) - (𝔼 b, f b)^2) else 0 := by
    simp only [mul_mul_mul_comm (c i) _ (c j), ← mul_expect]
    by_cases h : j = i
    · subst j
      rw [law.one i (fun b => f b * f b), ite_eq_left rfl]
      simp only [← sq]
      ring
    · rw [law.two _ _ (Ne.symm h) f f, ite_eq_right h, add_zero, sq]
  have sqsum (w : I → ℝ) : (∑ i, w i)^2 = ∑ i, ∑ j, w i * w j := by
    rw [sq, sum_mul]
    simp only [mul_sum]
  simp only [sqsum, expect_sum_comm, cross, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  simp only [← sum_mul]
  ring

theorem second_le [Nonempty B] (law : PairLaw u) (c : I → ℝ) (f : B → ℝ) {C : ℝ}
    (h₁ : (∑ i, c i)^2 ≤ C) (h₂ : (∑ i, c i^2) ≤ C) :
    (𝔼 r, (∑ i, c i * f (u i r))^2) ≤ C * (𝔼 b, (f b)^2) := by
  rw [second law]
  have v := mean_sq f
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr v),
    mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (𝔼 b, f b))]

end Laws

section Original
variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ}
    {S : Setup P bits} {W : Wire P} {σ : Type} {A : Indexed.Family σ}
    {I R : Type} [Fintype I] [Fintype R]

abbrev At (S : Setup P bits) (D N L : ℕ → ℕ) (z : ℕ) (X : Type) :=
  Seed S z → Bits (L z) → Bits (tapeLength S D N z) → X

def error (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) (c : At S D N L z (I → ℝ)) (u : At S D N L z (I → R → Seed S z)) : ℝ :=
  𝔼 x, 𝔼 ω, 𝔼 t, 𝔼 ρ, (∑ i, c x ω t i *
    avg S W D N q L A z k x ω (u x ω t i ρ) t)^2

theorem error_le (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) (C : ℝ) (c : At S D N L z (I → ℝ)) (u : At S D N L z (I → R → Seed S z))
    (hu : ∀ x ω t, PairLaw (u x ω t))
    (hc : ∀ x ω t, (∑ i, c x ω t i)^2 ≤ C ∧ (∑ i, c x ω t i^2) ≤ C) :
    error S W D N q L A z k c u ≤ C * mixed S W D N q L A z k := by
  unfold error mixed
  simp only [mul_expect]
  refine expect_le_expect fun x _ => expect_le_expect fun ω _ => ?_
  rw [expect_comm univ univ (fun (b : Seed S z) (t : Bits (tapeLength S D N z)) =>
    C * (𝔼 y, 𝔼 v, arm S W D N q A z k (List.ofFn ω) x b y t v)^2)]
  refine expect_le_expect fun t _ => ?_
  rw [← mul_expect]
  exact second_le (hu x ω t) (c x ω t) (fun b => avg S W D N q L A z k x ω b t)
    (hc x ω t).1 (hc x ω t).2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

omit [Fintype I] [Fintype R] in

theorem simultaneous {s : σ ↪ Word} (p : Inputs S W m q r) (hk : HKR S W)
    (ht : Indexed.Time s A) (hd : ComputableInPolyTime D encUnary encUnary)
    (hn : ComputableInPolyTime N encUnary encUnary)
    (hl : ComputableInPolyTime L encUnary encUnary) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (J T : Type) [Fintype J] [Fintype T] (C : ℝ), 0 ≤ C →
      ∀ (c : At S D N L z (J → ℝ)) (u : At S D N L z (J → T → Seed S z)),
        (∀ x ω t, PairLaw (u x ω t)) →
        (∀ x ω t, (∑ i, c x ω t i)^2 ≤ C ∧ (∑ i, c x ω t i^2) ≤ C) →
        error S W D N q L A z k c u ≤ C * ε z := by
  obtain ⟨ε,hε,bound⟩ := mixed_small p hk ht hd hn hl
  refine ⟨ε,hε,?_⟩
  intro z k pos up J T _ _ C nn c u hu hc
  exact (error_le S W D N q L A z k C c u hu hc).trans
    (mul_le_mul_of_nonneg_left (bound z k pos up) nn)

end Original

#print axioms second
#print axioms second_le
#print axioms error_le
#print axioms simultaneous

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.ShiftKernel
end
