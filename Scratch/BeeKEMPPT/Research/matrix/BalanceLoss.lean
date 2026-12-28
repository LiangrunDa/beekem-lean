import Scratch.BeeKEMPPT.Research.matrix.BalanceDual
import Scratch.BeeKEMPPT.Research.matrix.BalanceSwap

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset Real
open scoped BigOperators

def rate (n r : ℕ) (D : ℝ) : ℝ := 2 * D * Real.sqrt (2 * r * log (n*2+1) / n)

variable {n : ℕ} [NeZero n] {R Ω : Type} [Fintype R] {D : ℝ}

def table (z : Fin n → Ω → R → ℝ) (x : Fin n → Ω) (i : Fin n) : R → ℝ := z i (x i)

def minimum (a : Fin n → R → ℝ) := optimum a / (n:ℝ)

omit [NeZero n] in
theorem minimum_exists (a : Fin n → R → ℝ) :
    ∃ w, Feasible a w ∧ (𝔼 i, (1-w i)) = minimum a := by
  obtain ⟨w,hw,eq⟩ := strong_duality a
  refine ⟨w,hw,?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, minimum, ← eq]
  rfl

omit [NeZero n] in
theorem minimum_le (a : Fin n → R → ℝ) {w : Fin n → ℝ} (hw : Feasible a w) :
    minimum a ≤ 𝔼 i, (1-w i) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (weak_duality a hw) (Nat.cast_nonneg _)

theorem minimum_range (a : Fin n → R → ℝ) : 0 ≤ minimum a ∧ minimum a ≤ 1 := by
  obtain ⟨w,hw,eq⟩ := minimum_exists a
  rw [← eq]
  exact ⟨expect_nonneg fun i _ ↦ sub_nonneg.mpr (hw.1.2 i),
    expect_le univ_nonempty fun i _ ↦ sub_le_self _ (hw.1.1 i)⟩

private theorem normalize (R : Type) [Fintype R] :
    2*D*penalty (Fin n) R / (n:ℝ) = rate n (Fintype.card R) D := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [penalty, cap, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat]
  have eq : 2 * (n:ℝ) * (Fintype.card R * log (n*2+1)) =
      (n:ℝ)^2 * (2 * Fintype.card R * log (n*2+1) / n) := by field_simp
  rw [eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le, rate]
  field_simp

variable [Fintype Ω] [Nonempty Ω] (z : Fin n → Ω → R → ℝ)

theorem loss_bound (hD : 1 ≤ D) (hc : Controlled z D) :
    (𝔼 x, minimum (table z x)) ≤ rate n (Fintype.card R) D := by
  have sup : (𝔼 x, optimum (table z x)) ≤ 2*D*penalty (Fin n) R := by
    refine le_of_forall_pos_le_add fun ε he ↦ ?_
    have near (x : Fin n → Ω) :
        ∃ v, optimum (table z x) ≤ price (table z x) v + ε := by
      obtain ⟨_,⟨v,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (price (table z x)))
        (sub_lt_self (optimum (table z x)) he)
      exact ⟨v, (sub_lt_iff_lt_add.mp hv).le⟩
    choose pick hp using near
    refine (expect_le_expect fun x _ ↦ hp x).trans ?_
    rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add_left (price_bound z pick hD hc) _
  simp only [minimum, ← expect_div]
  exact (div_le_div_of_nonneg_right sup (Nat.cast_nonneg n)).trans_eq (normalize R)

theorem sparse_weights {J : Fin n → Type} [∀ i, Fintype (J i)]
    (M : ∀ i, Modes Ω (J i)) (b : ∀ i, R → J i → ℝ)
    (hz : ∀ i w j, z i w j = (M i).sum (b i j) w)
    (hD : 1 ≤ D) (size : ∀ i, (Fintype.card (J i) : ℝ) ≤ D) :
    ∃ w : (Fin n → Ω) → Fin n → ℝ,
      (∀ x, Feasible (table z x) (w x)) ∧
      (∀ x, (𝔼 i, (1 - w x i)) = minimum (table z x)) ∧
      (𝔼 x, 𝔼 i, (1 - w x i)) ≤ rate n (Fintype.card R) D := by
  choose w hw he using fun x ↦ minimum_exists (table z x)
  refine ⟨w,hw,he,?_⟩
  simp_rw [he]
  exact loss_bound z hD (modes_control z M b hz hD size)

end Proofs.BeeKEM.Security.Balance
