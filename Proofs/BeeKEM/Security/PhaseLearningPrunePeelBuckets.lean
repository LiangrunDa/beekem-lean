module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelProduct
public import Proofs.BeeKEM.Security.PhaseLearningPruneFractionBits
public import Proofs.BeeKEM.Security.PhaseLearningPruneFractionGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open MeasureTheory
open Joint (limits)

variable {m q W k d B r : Nat} {F : Feature m q W} {pool : Set (Trace m)}
    (w : Odds d) (D : Buckets m q d) (L : Limits m q)

def request : Gate d :=
  fun i b ↦ !(Fraction.used D L i) || (b == D.marked L i)

theorem request_iff (x : Fin d → Bool) :
    (∀ i, request D L i (x i) = true) ↔
      ∀ i ∈ Fraction.pins D L, x i = D.marked L i := by
  simp only [request,Fraction.pins,Finset.mem_filter,Finset.mem_univ,true_and,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  exact forall_congr' fun i ↦ by cases Fraction.used D L i <;> simp

def tests (F : Feature m q W) (k : Nat) : Rules m d :=
  fun v ↦ request D (limits F k v)

theorem compatible (sep : ∀ v ∈ pool, D.Separated (limits F k v)) :
    Compatible F k pool (tests D F k) := by
  intro x hx y hy same
  choose b h using same
  have fits (v) (hv : v ∈ pool) (hit : ∀ i, tests D F k v i (b i) = true) :
      (limits F k v).Fits (Fraction.applyBits D b) :=
    (Fraction.fit_iff D _ (sep v hv) b).mpr ((request_iff D _ b).mp hit)
  have left := fits x hx (fun i ↦ (h i).1)
  have right := fits y hy (fun i ↦ (h i).2)
  exact (Fraction.independent_iff (F := F) (k := k)
    (s := {v | (limits F k v).Fits (Fraction.applyBits D b)})).mpr
    ⟨_,fun _ hit ↦ hit⟩ x left y right

noncomputable def ratio (i : Fin d) (b : Bool) : ℝ :=
  (w.weight i b : ℝ) / (total w i : ℝ)

theorem single_ratio (i : Fin d) :
    (goodBit w (request D L) i : ℝ) / total w i =
      if Fraction.used D L i then ratio w i (D.marked L i) else 1 := by
  have pos : 0 < (total w i : ℝ) := by exact_mod_cast w.positive i
  by_cases pin : Fraction.used D L i = true
  · cases mark : D.marked L i <;> simp [goodBit,request,pin,mark,bit,ratio]
  have h : goodBit w (request D L) i = total w i := by
    simp [goodBit,request,Bool.eq_false_iff.mpr pin,bit,total]
  rw [h,div_self pos.ne',ite_eq_right pin]

theorem normalized :
    (product w (request D L) (List.finRange d) : ℝ) / denom w (List.finRange d) =
      ∏ i ∈ Fraction.pins D L, ratio w i (D.marked L i) := by
  simp only [product,denom,← List.ofFn_eq_map,List.prod_ofFn,Nat.cast_prod,
    ← Finset.prod_div_distrib,Fraction.pins,Finset.prod_filter,single_ratio]

theorem heavy_iff (pos : 0 < B) :
    Heavy w B (request D L) ↔
      1 / (B : ℝ) ≤ ∏ i ∈ Fraction.pins D L, ratio w i (D.marked L i) := by
  have p : 0 < (B : ℝ) := by exact_mod_cast pos
  have h : 0 < (denom w (List.finRange d) : ℝ) := by exact_mod_cast denom_pos w _
  rw [← normalized,div_le_div_iff₀ p h,one_mul,mul_comm]
  unfold Heavy
  exact_mod_cast Iff.rfl

theorem of_product (pos : 0 < B)
    (sep : ∀ v ∈ pool, D.Separated (limits F k v))
    (large : ∀ v ∈ pool,
      1 / (B:ℝ) ≤ ∏ i ∈ Fraction.pins D (limits F k v), ratio w i (D.marked (limits F k v) i)) :
    Good F k B pool (action w (tests D F k)) :=
  good w (fun x h ↦ (heavy_iff w D _ pos).mpr (large x h)) (compatible D sep)

variable (μ : Fin d → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]

theorem of_probability (pos : 0 < B)
    (law : ∀ i b, (μ i).real {b} = ratio w i b)
    (large : ∀ v ∈ pool, 1 / (B:ℝ) ≤ (Measure.pi μ).real
      {x | (limits F k v).Fits (Fraction.applyBits D x)}) :
    Good F k B pool (action w (tests D F k)) := by
  have sep (v) (mem : v ∈ pool) : D.Separated (limits F k v) := by
    by_contra no
    have empty : {x | (limits F k v).Fits (Fraction.applyBits D x)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hit ↦ no (D.separated_of_fit _ hit)
    have le := large v mem
    rw [empty,measureReal_empty] at le
    exact (not_le_of_gt (by positivity)) le
  apply of_product w D pos sep
  intro v mem
  simpa only [Fraction.probability D _ μ (sep v mem),law] using large v mem

def fair (d : Nat) : Odds d := ⟨fun _ _ ↦ 1,fun _ ↦ by decide⟩

theorem of_few (sep : ∀ v ∈ pool, D.Separated (limits F k v))
    (few : ∀ v ∈ pool, (Fraction.pins D (limits F k v)).card ≤ r) :
    Good F k (2^r) pool (action (fair d) (tests D F k)) := by
  apply of_product (fair d) D (by positivity) sep
  intro v mem
  have uniform (i : Fin d) (b) : ratio (fair d) i b = 1/2 := by
    norm_num [ratio,total,fair]
  simp only [uniform,Finset.prod_const,div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (few v mem))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product
