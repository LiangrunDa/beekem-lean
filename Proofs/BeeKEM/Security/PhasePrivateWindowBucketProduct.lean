module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler.Bucket

open Pack.Labeling (Buckets Limits Site)
open Joint (limits)
open Joint.Meter.Color (Lookup)
open Peel.Product
open Lottery.Retry (Dense hits)

section Digits

variable {n w u : Nat}

def digits (n w : Nat) :
    Fin (2^(w*n)) ≃ (Fin n → Fin (2^w)) :=
  (finCongr (pow_mul 2 w n)).trans finFunctionFinEquiv.symm

noncomputable def chance (g : Fin u → Bool) (b : Bool) : ℝ :=
  ((Finset.univ.filter fun v ↦ g v = b).card : ℝ) / (u : ℝ)

theorem independent (n w : Nat) (p : Fin n → Fin (2^w) → Bool) :
    mean (fun j : Fin (2^(w*n)) ↦ if ∀ i, p i (digits n w j i) = true then (1:ℝ) else 0) =
      ∏ i, chance (p i) true := by
  let F : (Fin n → Fin (2^w)) → ℝ := fun x ↦ if ∀ i, p i (x i) = true then 1 else 0
  have sum : ∑ x, F x = ∏ i, ((Finset.univ.filter fun v ↦ p i v = true).card : ℝ) := by
    simp only [F, Finset.natCast_card_filter]
    rw [Fintype.prod_sum (fun i v ↦ if p i v = true then (1:ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.prod_boole (M₀ := ℝ) (p := fun i ↦ p i (x i) = true)]
    by_cases ok : ∀ i, p i (x i) = true <;> simp only [ok, ↓reduceIte]
  change (∑ j, F (digits n w j)) / (↑(2^(w*n) : Nat) : ℝ) = _
  rw [Equiv.sum_comp,sum]
  simp only [chance,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Nat.cast_pow, pow_mul]

def draw (g : Fin n → Fin (2^w) → Bool) (j : Fin (2^(w*n))) : Fin n → Bool :=
  fun i ↦ g i (digits n w j i)

def correct (g : Fin n → Fin (2^w) → Bool) (S : Finset (Fin n)) (f : Fin n → Bool)
    (j : Fin (2^(w*n))) : Bool :=
  decide (∀ i ∈ S, draw g j i = f i)

theorem product (g : Fin n → Fin (2^w) → Bool) (S : Finset (Fin n)) (f : Fin n → Bool) :
    ((hits (correct g S f)).card : ℝ) / (↑(2^(w*n) : Nat) : ℝ) =
      ∏ i ∈ S, chance (g i) (f i) := by
  let p := fun (i : Fin n) (v : Fin (2^w)) ↦ decide (i ∈ S → g i v = f i)
  have eq (i : Fin n) : chance (p i) true = if i ∈ S then chance (g i) (f i) else 1 := by
    by_cases mem : i ∈ S <;> simp [p,chance,mem]
  have all := independent n w p
  simp only [eq,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at all
  rw [← all]
  simp [mean, hits, correct, draw, p, Finset.sum_boole]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, imp_iff_not_or]

end Digits

end Sampler.Bucket

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
