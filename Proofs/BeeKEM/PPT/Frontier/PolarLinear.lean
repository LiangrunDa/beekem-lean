module

public import Proofs.BeeKEM.PPT.Frontier.PolarBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Polar

open Finset
open Lottery.Retry (mean)
open Levels.Family (add_small cut)
open Residual (magnitude Amount)
open scoped ENNReal

variable {α : Type} {q : Nat → Nat}

theorem finite_total (s : Finset α) (f : α → Amount)
    (ok : ∀ i, UniformSmall (magnitude (cut q (f i)))) :
    UniformSmall (magnitude (cut q (fun z k ↦ ∑ i ∈ s, f i z k))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨_,Negligible.zero,fun _ _ _ ↦ by simp [magnitude,cut]⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact add_small (ok a) ih

theorem signed_total (s : Finset α) (n : α → Nat) (f : α → Amount)
    (ok : ∀ i, UniformSmall (magnitude (cut q (f i)))) :
    UniformSmall (magnitude (cut q (fun z k ↦ ∑ i ∈ s, (-1 : ℝ) ^ n i * f i z k))) := by
  refine finite_total s (fun i z k ↦ (-1 : ℝ) ^ n i * f i z k) ?_
  intro i
  refine (ok i).mono fun z k _ ↦ ?_
  simp only [cut,magnitude,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,le_refl]

theorem mean_linear {n : Nat} (s : Finset α) (w : α → ℝ) (f : Fin n → α → ℝ) (c : ℝ) :
    (mean fun a ↦ c * ∑ i ∈ s, w i * f a i) = c * ∑ i ∈ s, w i * mean (fun a ↦ f a i) := by
  simp only [mean,← mul_sum,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  simp only [← mul_sum]

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
