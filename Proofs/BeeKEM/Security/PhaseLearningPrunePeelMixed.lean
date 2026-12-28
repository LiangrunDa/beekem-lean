module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelSparse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Mixed

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Joint (limits)

variable {m q d k s r W B : Nat} {F : Feature m q W} {pool : Set (Trace m)}

def odds (H : Fin d → Bool) : Odds d where
  weight i b := if H i then 1 else (Sparse.bias d).weight i b
  positive i := by
    split
    · decide
    exact (Sparse.bias d).positive i

def factor (d s r : Nat) := 2^s * Sparse.factor d r

theorem pos (d s r : Nat) : 0 < factor d s r :=
  Nat.mul_pos (by positivity) (Sparse.factor_pos d r)

theorem poly {d s : Nat → Nat} (pd : PolyBound d)
    (ps : PolyBound (fun z ↦ 2^(s z))) (r : Nat) :
    PolyBound (fun z ↦ factor (d z) (s z) r) :=
  ps.mul (Sparse.factor_poly pd r)

def first (H : Fin d → Bool) (S : Finset (Fin d)) := S.filter (fun i ↦ H i = true)
def rest (H : Fin d → Bool) (S : Finset (Fin d)) := S.filter (fun i ↦ ¬ H i = true)

def Few (H : Fin d → Bool) (D : Buckets m q d) (L : Limits m q) (s r : Nat) : Prop :=
  D.Separated L ∧ (first H (Fraction.pins D L)).card ≤ s ∧
    ((rest H (Fraction.pins D L)).filter (fun i ↦ D.marked L i = true)).card ≤ r

theorem joint (H : Fin d → Bool) (S : Finset (Fin d)) (f : Fin d → Bool)
    (count : (first H S).card ≤ s) (few : ((rest H S).filter fun i ↦ f i = true).card ≤ r) :
    1 / (factor d s r : ℝ) ≤ ∏ i ∈ S, ratio (odds H) i (f i) := by
  have fair : ∏ i ∈ first H S, ratio (odds H) i (f i) = (1/2:ℝ)^(first H S).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    exact fun i hi ↦ by norm_num [ratio,total,odds,(Finset.mem_filter.mp hi).2]
  have biased : ∏ i ∈ rest H S, ratio (odds H) i (f i) =
      ∏ i ∈ rest H S, ratio (Sparse.bias d) i (f i) := by
    apply Finset.prod_congr rfl
    exact fun i hi ↦ by simp [ratio,total,odds,Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2]
  unfold first at fair
  unfold rest at biased
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ H i = true),fair,biased]
  have le : ((1:ℝ)/2)^s ≤ (1/2:ℝ)^(first H S).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) count
  refine le_trans ?_ (mul_le_mul le (Sparse.joint _ _ few) (by positivity) (by positivity))
  simp only [factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact le_of_eq (by ring)

theorem Few.dense {H : Fin d → Bool} {D : Buckets m q d} {L : Limits m q}
    (ok : Few H D L s r) (room : factor d s r ≤ B) :
    Dense (odds H) D L B := by
  have positive := (pos d s r).trans_le room
  refine (dense_product _ _ _ positive).mpr ⟨ok.1,?_⟩
  have nz : 0 < (factor d s r : ℝ) := by exact_mod_cast pos d s r
  exact (one_div_le_one_div_of_le nz (Nat.cast_le.mpr room)).trans
    (joint _ _ _ ok.2.1 ok.2.2)

theorem good (H : Fin d → Bool) (D : Buckets m q d)
    (ok : ∀ v ∈ pool, ∃ s r, Few H D (limits F k v) s r ∧ factor d s r ≤ B) :
    Good F k B pool (action (odds H) (tests D F k)) := by
  refine dense_good _ _ fun v mem ↦ ?_
  obtain ⟨s,r,h,room⟩ := ok v mem
  exact h.dense room

theorem no_fair (d : Nat) :
    odds (fun _ : Fin d ↦ false) = Sparse.bias d := rfl

theorem all_biased {D : Buckets m q d} {L : Limits m q} :
    Few (fun _ ↦ false) D L 0 r ↔ Sparse.Few D L r := by
  simp [Few,first,rest,Sparse.Few,Sparse.marked]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Mixed
