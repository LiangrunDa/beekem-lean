import Scratch.BeeKEMPPT.ShiftKernel

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.ShiftKernel

open Finset
open scoped BigOperators Classical

variable {I B : Type} [AddCommGroup I] [Fintype I] [Fintype B]

structure Shifts (p : I → Equiv.Perm B) : Prop where
  zero (w : B) : p 0 w = w
  plus (i h : I) (w : B) : p (i+h) w = p h (p i w)

variable {p : I → Equiv.Perm B}

omit [Fintype I] in
theorem Shifts.cross (hp : Shifts p) (c : B → I → ℝ) (f : B → ℝ) (i h : I) :
    (𝔼 w, (c w i * f (p i w)) * (c w (i+h) * f (p (i+h) w))) =
    𝔼 w, (c ((p i).symm w) i * c ((p i).symm w) (i+h)) * (f w * f (p h w)) := by
  refine Fintype.expect_equiv (p i) _ _ fun w => ?_
  rw [Equiv.symm_apply_apply, hp.plus]
  ring

def autocorr (p : I → Equiv.Perm B) (c : B → I → ℝ) (w : B) (h : I) : ℝ :=
  ∑ i, c ((p i).symm w) i * c ((p i).symm w) (i+h)

theorem Shifts.energy (hp : Shifts p) (c : B → I → ℝ) (f : B → ℝ) :
    (𝔼 w, (∑ i, c w i * f (p i w))^2) =
      𝔼 w, ∑ h, autocorr p c w h * (f w * f (p h w)) := by
  have decomp (g : I → ℝ) : (∑ i, g i)^2 = ∑ i, ∑ h, g i * g (i+h) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)).symm
  simp only [decomp,expect_sum_comm,hp.cross c f,autocorr,sum_mul]
  rw [sum_comm]

theorem Shifts.isometry (hp : Shifts p) (c : B → I → ℝ)
    (hc : ∀ w h, autocorr p c w h = if h = 0 then 1 else 0) (f : B → ℝ) :
    (𝔼 w, (∑ i, c w i * f (p i w))^2) = 𝔼 w, f w ^ 2 := by
  rw [hp.energy]
  simp only [hc, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hp.zero, sq]

theorem Shifts.localIso (hp : Shifts p) (c : B → I → ℝ)
    (keep : ∀ w i, c w i ≠ 0 → c (p i w) = c w)
    (back : ∀ w i, c w i ≠ 0 → c ((p i).symm w) = c w)
    (hc : ∀ w h, (∑ i, c w i * c w (i+h)) = if h = 0 then 1 else 0) (f : B → ℝ) :
    (𝔼 w, (∑ i, c w i * f (p i w))^2) = 𝔼 w, f w ^ 2 := by
  refine hp.isometry c (fun w h => ?_) f
  rw [autocorr, ← hc w h]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : c w i = 0
  · by_cases b : c ((p i).symm w) i = 0
    · rw [a, b, zero_mul, zero_mul]
    · have e := keep ((p i).symm w) i b
      rw [Equiv.apply_symm_apply] at e
      rw [← e]
  · rw [back w i a]

section Actual
open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Levels.Family
set_option synthInstance.maxSize 1024

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type}

omit [Fintype B] in

theorem shift_mixed (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ)
    (A : Indexed.Family σ) (z k : ℕ)
    (π : At S D N L z (I → Equiv.Perm (Seed S z)))
    (c : At S D N L z (Seed S z → I → ℝ))
    (hp : ∀ x ω t, Shifts (π x ω t))
    (hc : ∀ x ω t w h, autocorr (π x ω t) (c x ω t) w h = if h = 0 then 1 else 0) :
    (𝔼 x, 𝔼 ω, 𝔼 t, 𝔼 w, (∑ i, c x ω t w i *
      avg S W D N q L A z k x ω (π x ω t i w) t)^2) =
        mixed S W D N q L A z k := by
  unfold mixed
  refine expect_congr rfl fun x _ => expect_congr rfl fun ω _ => ?_
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun t _ => (hp x ω t).isometry (c x ω t)
    (hc x ω t) (fun b => avg S W D N q L A z k x ω b t)
end Actual

#print axioms Shifts.cross
#print axioms Shifts.energy
#print axioms Shifts.isometry
#print axioms Shifts.localIso
#print axioms shift_mixed

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.ShiftKernel
end
