import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset
open scoped BigOperators Classical

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq A]

def mask (z : A → R → ℝ) (t : ℝ) (v : R → ℝ) :=
  univ.filter fun j ↦ t ≤ z j ⬝ᵥ v

def patterns (z : A → R → ℝ) (t : ℝ) : Finset (Finset A) :=
  univ.filter fun s ↦ ∃ v, mask z t v = s

omit [DecidableEq A] in
theorem mask_mem (z : A → R → ℝ) (t : ℝ) (v : R → ℝ) :
    mask z t v ∈ patterns z t := mem_filter.mpr ⟨mem_univ _, v, rfl⟩

private theorem realize {z : A → R → ℝ} {t : ℝ} {s : Finset A}
    (h : (patterns z t).Shatters s) (p : s → Prop) :
    ∃ v, ∀ i : s, (t ≤ z i ⬝ᵥ v ↔ p i) := by
  let T := s.filter (fun i ↦ ∃ hi : i ∈ s, p ⟨i,hi⟩)
  obtain ⟨S,hS,hs⟩ := h (filter_subset _ s : T ⊆ s)
  obtain ⟨v,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨v, fun i ↦ ?_⟩
  have hm : i.val ∈ s ∩ mask z t v ↔ i.val ∈ T := by rw [hs]
  simpa [mask, T, i.property] using hm

theorem shatter_independent {z : A → R → ℝ} {t : ℝ} {s : Finset A}
    (h : (patterns z t).Shatters s) : LinearIndependent ℝ (fun i : s ↦ z i) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  obtain ⟨v,hv⟩ := realize h (fun i ↦ 0 < c i)
  obtain ⟨w,hw⟩ := realize h (fun i ↦ c i < 0)
  let u (i : s) := c i * (z i ⬝ᵥ (v-w))
  have pos (i : s) (hi : c i ≠ 0) : 0 < u i := by
    unfold u
    rw [dotProduct_sub]
    rcases hi.lt_or_gt with hi | hi
    · exact mul_pos_of_neg_of_neg hi (sub_neg.mpr
        ((lt_of_not_ge ((hv i).not.mpr hi.not_gt)).trans_le ((hw i).mpr hi)))
    · exact mul_pos hi (sub_pos.mpr
        ((lt_of_not_ge ((hw i).not.mpr hi.not_gt)).trans_le ((hv i).mpr hi)))
  have nonneg (i : s) : 0 ≤ u i := by
    by_cases he : c i = 0
    · simp [u,he]
    · exact (pos i he).le
  have sumzero : ∑ i, u i = 0 := by
    have hd := congrArg (fun a ↦ a ⬝ᵥ (v-w)) hc
    simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, u] using hd
  intro i
  by_contra hi
  exact (pos i hi).ne' ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ nonneg j)).mp sumzero i
    (mem_univ i))

private theorem geometric (n d : ℕ) : ∑ k ∈ range (d+1), n^k ≤ (n+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ' n, ← mul_sum]
    rw [pow_succ' (n+1), add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left n ih) (Nat.one_le_pow _ _ (by omega))

theorem patterns_card (z : A → R → ℝ) (t : ℝ) :
    (patterns z t).card ≤ (Fintype.card A+1) ^ Fintype.card R := by
  have vc : (patterns z t).vcDim ≤ Fintype.card R := by
    refine Finset.sup_le fun s hs ↦ ?_
    simpa only [Fintype.card_coe, Module.finrank_pi] using
      (shatter_independent (mem_shatterer.mp hs)).fintype_card_le_finrank
  refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
  rw [← Nat.range_succ_eq_Iic]
  exact (sum_le_sum fun i _ ↦ Nat.choose_le_pow _ i).trans
    ((geometric _ _).trans (Nat.pow_le_pow_right (by omega) vc))

end Proofs.BeeKEM.Security.Balance
