import Scratch.BeeKEMPPT.Research.matrix.BalancePatterns
import Scratch.BeeKEMPPT.Research.matrix.BalanceLayer
import Scratch.BeeKEMPPT.Research.matrix.BalanceClip
import Scratch.BeeKEMPPT.Research.fresh_probability.Signs
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset Real
open scoped BigOperators
open _root_.BeeKEM.Research.FreshProbability (signed selected)

variable {I R C : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype C]

def integrate (I : Type) [Fintype I] [DecidableEq I] :
    (((I → Bool) × (I × Bool)) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 s, signed (fun i ↦ f (s,i,true) - f (s,i,false)) s
  map_add' f g := by
    rw [← expect_add_distrib]
    refine expect_congr rfl fun s _ ↦ ?_
    rw [signed, signed, signed, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by cases s i <;> simp <;> ring
  map_smul' a f := by
    change _ = a * _
    rw [mul_expect]
    refine expect_congr rfl fun s _ ↦ ?_
    rw [signed, signed, mul_sum]
    exact sum_congr rfl fun i _ ↦ by cases s i <;> simp <;> ring

def cap (I R : Type) [Fintype I] [Fintype R] : ℝ :=
  Fintype.card R * log ((Fintype.card (I × Bool) : ℝ) + 1)

def penalty (I R : Type) [Fintype I] [Fintype R] : ℝ :=
  Real.sqrt (2 * Fintype.card I * cap I R)

variable [Nonempty I]

theorem price_selection [Nonempty C] (v : C → I → ℝ)
    (hv : ∀ c i, (v c i)^2 ≤ 1) (pick : (I → Bool) → C) (L : ℝ)
    (bound : log (Fintype.card C) ≤ L) :
    (𝔼 s, signed (v (pick s)) s) ≤ Real.sqrt (2 * Fintype.card I * L) := by
  let M := 𝔼 s, signed (v (pick s)) s
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have aux (a : ℝ) : a * M ≤ L + n*(a^2/2) := by
    unfold M
    rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
    exact ((div_le_iff₀' (by positivity)).mpr (selected a v hv pick)).trans
      (add_le_add_left bound _)
  have h := aux (M/n)
  field_simp at h
  apply le_trans (le_abs_self _)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  change M^2 ≤ 2*n*L
  linarith

theorem indicator_bound (z : I × Bool → R → ℝ) (t : ℝ) (choose : (I → Bool) → R → ℝ) :
    integrate I (fun p ↦ if t ≤ z p.2 ⬝ᵥ choose p.1 then 1 else 0) ≤ penalty I R := by
  let F := patterns z t
  let : Nonempty F := ⟨⟨mask z t 0, mask_mem z t _⟩⟩
  let val := fun (a : F) (j : I × Bool) ↦ if j ∈ a.val then (1:ℝ) else 0
  let v := fun (a : F) (i : I) ↦ val a (i,true) - val a (i,false)
  let pick := fun s ↦ (⟨mask z t (choose s),mask_mem z t _⟩ : F)
  have hv (a : F) (i : I) : (v a i)^2 ≤ 1 := by
    dsimp only [v,val]
    split_ifs <;> norm_num
  have hl : log (Fintype.card F) ≤ cap I R := by
    have ht : (Fintype.card F : ℝ) ≤
        ((Fintype.card (I × Bool) : ℝ) + 1) ^ Fintype.card R := by
      exact_mod_cast (show Fintype.card F ≤ _ by rw [Fintype.card_coe]; exact patterns_card z t)
    have hh := log_le_log (Nat.cast_pos.mpr Fintype.card_pos) ht
    rw [log_pow] at hh
    exact hh
  have eq (s : I → Bool) (j : I × Bool) : val (pick s) j =
      if t ≤ z j ⬝ᵥ choose s then 1 else 0 := by
    simp [val, pick, mask]
  have bound := price_selection v hv pick _ hl
  simp only [v, eq] at bound
  exact bound

theorem clipped_bound (z : I × Bool → R → ℝ) (choose : (I → Bool) → R → ℝ)
    {D : ℝ} (hD : 1 ≤ D) :
    integrate I (fun p ↦ clip D (z p.2 ⬝ᵥ choose p.1)) ≤ 2*D*penalty I R := by
  have hz : integrate I (fun _ ↦ 1 - 2*D) = 0 := by simp [integrate, signed]
  rw [show 2*D*penalty I R = (1-(1-2*D))*penalty I R by ring]
  refine layer (integrate I) (by linarith : 1-2*D ≤ (1:ℝ))
    (Real.sqrt_nonneg _) hz _ (fun _ ↦ clip_range hD _) ?_
  intro t ht ht'
  have same (x : ℝ) : (t ≤ clip D x) ↔ t ≤ x := by
    simp only [clip, le_max_iff, le_min_iff, ht.not_ge, ht', false_or, true_and]
  simp only [same]
  exact indicator_bound z t choose

end Proofs.BeeKEM.Security.Balance
