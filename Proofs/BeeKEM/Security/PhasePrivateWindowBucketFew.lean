module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketCoins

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

variable {m q n a b : Nat}

def price (n a b : Nat) := Mixed.factor (half n - 1) a b

theorem price_pos (n a b : Nat) : 0 < price n a b := Mixed.pos ..

theorem price_poly {n a : Nat → Nat} (pn : PolyBound n)
    (pa : PolyBound (fun z ↦ 2^(a z))) (b : Nat) :
    PolyBound (fun z ↦ price (n z) (a z) b) := by
  obtain ⟨c,t,le⟩ := half_poly pn
  have cap : PolyBound (fun z ↦ half (n z)-1) :=
    ⟨c,t,fun z hz ↦ (Nat.sub_le _ _).trans (le z hz)⟩
  exact Mixed.poly cap pa b

theorem sparse_product (H : Fin n → Bool) (S : Finset (Fin n)) (f : Fin n → Bool)
    (all : ∀ i ∈ S, ¬ H i = true)
    (few : (S.filter fun i ↦ f i = true).card ≤ b) :
    1 / (Sparse.factor (half n - 1) b : ℝ) ≤ ∏ i ∈ S, chance (coins H i) (f i) := by
  let u := half n - 1
  have room := up n
  have bound : n ≤ u := Nat.le_sub_one_of_lt room
  have re : ((u : ℝ)+1) = half n := by
    exact_mod_cast (show u+1 = half n by unfold u; omega)
  let yes := S.filter fun i ↦ f i = true
  let no := S.filter fun i ↦ ¬ f i = true
  have y : ∏ i ∈ yes, chance (coins H i) (f i) = (1/(2*(u:ℝ)+2))^yes.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hi
    rw [biased (all i mem),eq,← re]
    rw [show 2*((u:ℝ)+1) = 2*u+2 by ring]
    rfl
  have z : ∏ i ∈ no, chance (coins H i) (f i) = ((2*(u:ℝ)+1)/(2*u+2))^no.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hi
    rw [biased (all i mem),Bool.eq_false_iff.mpr eq,← re]
    norm_num
    ring
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ f i = true),y,z]
  have coin : (1:ℝ)/(2*u+2) ≤ 1 := by field_simp; linarith
  have count : no.card ≤ u :=
    ((Finset.card_le_univ no).trans_eq (Fintype.card_fin n)).trans bound
  refine le_trans ?_ (mul_le_mul (pow_le_pow_of_le_one (by positivity) coin few)
    (Sparse.stay count) (by positivity) (by positivity))
  change 1 / (Sparse.factor u b : ℝ) ≤ _
  simp only [Sparse.factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,div_pow,one_pow]
  exact le_of_eq (by ring)

theorem few {H : Fin n → Bool} {D : Buckets m q n} {T : Limits m q}
    (ok : Mixed.Few H D T a b) : Sufficient D (coins H) T (price n a b) := by
  refine ⟨ok.1,?_⟩
  let S := Fraction.pins D T
  let f := D.marked T
  have eq : ∏ i ∈ Mixed.first H S, chance (coins H i) (f i) =
      (1/2:ℝ)^(Mixed.first H S).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    exact fun _ hi ↦ fair (Finset.mem_filter.mp hi).2 _
  have low := sparse_product H (Mixed.rest H S) f
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2) ok.2.2
  unfold Mixed.first at eq
  rw [← Finset.prod_filter_mul_prod_filter_not (Fraction.pins D T) (fun i ↦ H i = true),eq]
  have le : ((1:ℝ)/2)^a ≤ (1/2:ℝ)^(Mixed.first H S).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ok.2.1
  refine le_trans ?_ (mul_le_mul le low (by positivity) (by positivity))
  simp only [price,Mixed.factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact le_of_eq (by ring)

end Sampler.Bucket

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
