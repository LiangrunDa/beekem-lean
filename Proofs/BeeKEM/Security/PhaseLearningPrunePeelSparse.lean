module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelDensity
public import Proofs.BeeKEM.Security.PhaseCostMany

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Sparse

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Joint (limits)

variable {m q d r t W k : Nat} {F : Feature m q W} {pool : Set (Trace m)}

def bias (d : Nat) : Odds d where
  weight _ b := if b then 1 else 2*d+1
  positive _ := Nat.succ_pos _

def factor (d r : Nat) := 2*(2*d+2)^r

theorem factor_pos (d r : Nat) : 0 < factor d r := by unfold factor; positivity

theorem factor_poly {d : Nat → Nat} (pd : PolyBound d) (r : Nat) :
    PolyBound (fun z ↦ factor (d z) r) :=
  (PolyBound.const 2).mul (Many.Meter.pow_poly
    (((PolyBound.const 2).mul pd).add (PolyBound.const 2)) r)

def marked (D : Buckets m q d) (L : Limits m q) :=
  (Fraction.pins D L).filter fun i ↦ D.marked L i = true

def Few (D : Buckets m q d) (L : Limits m q) (r : Nat) : Prop :=
  D.Separated L ∧ (marked D L).card ≤ r

theorem stay (ht : t ≤ d) :
    (1:ℝ)/2 ≤ ((2*(d:ℝ)+1)/(2*d+2))^t := by
  have h : (t:ℝ) ≤ d := by exact_mod_cast ht
  have ge : (-2:ℝ) ≤ -(1/(2*d+2)) := by
    field_simp
    linarith
  have eq : ((2*(d:ℝ)+1)/(2*d+2)) = 1 + -(1/(2*d+2)) := by
    field_simp
    ring
  rw [eq]
  apply le_trans _ (one_add_mul_le_pow ge t)
  field_simp
  linarith

theorem joint (S : Finset (Fin d)) (f : Fin d → Bool)
    (few : (S.filter fun i ↦ f i = true).card ≤ r) :
    1 / (factor d r : ℝ) ≤ ∏ i ∈ S, ratio (bias d) i (f i) := by
  let yes := S.filter fun i ↦ f i = true
  let no := S.filter fun i ↦ ¬ f i = true
  have hyes : ∏ i ∈ yes, ratio (bias d) i (f i) = (1/(2*(d:ℝ)+2))^yes.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [(Finset.mem_filter.mp hi).2,ratio,bias,total,↓reduceIte,
      Bool.false_eq_true,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hno : ∏ i ∈ no, ratio (bias d) i (f i) = ((2*(d:ℝ)+1)/(2*d+2))^no.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2,ratio,bias,total,↓reduceIte,
      Bool.false_eq_true,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ f i = true),hyes,hno]
  have coin : (1:ℝ)/(2*d+2) ≤ 1 := by field_simp; linarith
  have count : no.card ≤ d := (Finset.card_le_univ no).trans_eq (Fintype.card_fin d)
  have steps := mul_le_mul (pow_le_pow_of_le_one (by positivity) coin few)
    (stay count) (by positivity) (by positivity)
  apply le_trans _ steps
  simp only [factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,div_pow,one_pow]
  exact le_of_eq (by ring)

theorem Few.dense {D : Buckets m q d} {L : Limits m q} (ok : Few D L r) :
    Dense (bias d) D L (factor d r) :=
  (dense_product _ _ _ (factor_pos d r)).mpr ⟨ok.1,joint _ _ ok.2⟩

theorem good (D : Buckets m q d)
    (ok : ∀ v ∈ pool, Few D (limits F k v) r) :
    Good F k (factor d r) pool (action (bias d) (tests D F k)) :=
  dense_good _ _ fun v hv ↦ (ok v hv).dense

theorem few_iff (D : Buckets m q d) (L : Limits m q) :
    Few D L r ↔ ∃ x : Fin d → Bool, L.Fits (Fraction.applyBits D x) ∧
      (Finset.univ.filter (fun i ↦ x i = true)).card ≤ r := by
  constructor
  · intro ok
    refine ⟨D.marked L,(Fraction.fit_iff D L ok.1 _).mpr (fun _ _ ↦ rfl),?_⟩
    apply le_trans _ ok.2
    apply Finset.card_le_card
    intro i hi
    have yes := (Finset.mem_filter.mp hi).2
    obtain ⟨c,need,addr⟩ := (D.marked_iff L i).mp yes
    exact Finset.mem_filter.mpr ⟨(Fraction.mem_pins D L i).mpr ⟨c,Or.inl need,addr⟩,yes⟩
  rintro ⟨x,fit,size⟩
  have sep := D.separated_of_fit L fit
  refine ⟨sep,(Finset.card_le_card ?_).trans size⟩
  intro i hi
  obtain ⟨pin,on⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Fraction.fit_iff D L sep x).mp fit i pin).trans on⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Sparse
