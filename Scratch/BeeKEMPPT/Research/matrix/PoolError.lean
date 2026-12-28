import Scratch.BeeKEMPPT.Research.matrix.PoolGap

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Matrix Finset
open scoped Matrix BigOperators Classical

variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : Operator I J}

theorem Projection.contract (hp : Projection P) (x : Cell I J → ℝ) :
    energy P x ≤ ∑ a, (x a)^2 := by
  let y := (C I J - P) *ᵥ x
  have eq : energy P x = ∑ a, x a * y a := by
    rw [energy_eq hp.supp hp.sq hp.sym, ← dotProduct_sub, ← sub_mulVec]
    rfl
  have h : (∑ a, 2 * (x a * y a)) ≤ ∑ a, ((x a)^2 + (y a)^2) :=
    sum_le_sum fun a _ ↦ by linarith [sq_nonneg (x a-y a)]
  rw [← mul_sum, sum_add_distrib, ← eq] at h
  change 2 * energy P x ≤ _ + energy P x at h
  linarith

theorem Projection.perm (hm : 2 ≤ Fintype.card J) (hp : Projection P) (π : Draw I J) :
    energy P (B π) ≤ capacity I J / ((Fintype.card J : ℝ)-1) := by
  let x := B π
  have he : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    have hv : (P *ᵥ x) ᵥ* P = x ᵥ* P := by
      rw [← vecMul_transpose, vecMul_vecMul, hp.sym,hp.sq]
    rw [dotProduct_mulVec,hv,← dotProduct_mulVec]
  have hn : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    rw [← he]
    exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [energy_eq hp.supp hp.sq hp.sym, full hm]
  exact sub_le_self _ hn

theorem Projection.noisy (hp : Projection P) (b x : Cell I J → ℝ) (d : ℝ) :
    d^2 * energy P b ≤ 2 * energy P x + 2 * ∑ a, (x a - d*b a)^2 := by
  have hc := hp.contract (x - d • b)
  refine le_trans (b := 2 * energy P x + 2 * energy P (x - d • b)) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num)))
  simp only [energy,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  linarith [sq_nonneg (2*((C I J-P) *ᵥ x) a - d*((C I J-P) *ᵥ b) a)]

variable [Fintype Ω] (π : Ω → Draw I J) (Q : Ω → Operator I J) (e : Operator I J)

theorem real_gap (hm : 2 ≤ Fintype.card J) (hp : ∀ w, Projection (Q w))
    (d : Ω → ℝ) (hc : Calibrated π (fun w ↦ (d w)^2) Q e) (he : ∀ a b, 0 ≤ e a b)
    (x : Ω → Cell I J → ℝ) {η : ℝ}
    (approx : (𝔼 w, ∑ a, (x w a - d w * B (π w) a)^2) ≤ η) :
    (𝔼 w, (d w)^2 * (capacity I J - (Q w).rank)) ≤ ((Fintype.card J : ℝ)-1) *
      (2*(𝔼 w, energy (Q w) (x w)) + 2*η + allowance e) := by
  have h : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hm
  have ha := expect_le_expect (s := univ)
    (fun w _ ↦ (hp w).noisy (B (π w)) (x w) (d w))
  rw [expect_add_distrib, ← mul_expect, ← mul_expect] at ha
  refine (rank_gap_le π _ Q e hm hp hc he).trans
    (mul_le_mul_of_nonneg_left ?_ (by linarith))
  linarith

theorem threshold_gap (hm : 2 ≤ Fintype.card J) (hp : ∀ w, Projection (Q w))
    (D : Ω → Prop) (hc : Calibrated π (fun w ↦ if D w then 1 else 0) Q e)
    (he : ∀ a b, 0 ≤ e a b)
    (x : Ω → Cell I J → ℝ) (E : Ω → Prop)
    (correct : ∀ w, D w → ¬E w → x w = B (π w))
    {η : ℝ} (err : (𝔼 w, if E w then (1:ℝ) else 0) ≤ η) :
    (𝔼 w, (if D w then (1:ℝ) else 0) * (capacity I J - (Q w).rank)) ≤
      ((Fintype.card J : ℝ)-1) * ((𝔼 w, (if D w then (1:ℝ) else 0) *
        energy (Q w) (x w)) + allowance e) + capacity I J * η := by
  have h : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hm
  let m : ℝ := Fintype.card J - (1:ℝ)
  have hm' : 0 < m := by unfold m; linarith
  have cap : 0 ≤ capacity I J :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let g := fun w ↦ if D w then (1:ℝ) else 0
  have point (w : Ω) :
      g w * energy (Q w) (B (π w)) ≤ g w * energy (Q w) (x w) +
        (capacity I J / m) * (if E w then (1:ℝ) else 0) := by
    by_cases he' : E w
    · rw [ite_eq_left he',mul_one]
      by_cases hd : D w
      · have hn : 0 ≤ energy (Q w) (x w) := sum_nonneg fun _ _ ↦ sq_nonneg _
        simp only [g,hd,↓reduceIte,one_mul]
        exact ((hp w).perm hm (π w)).trans (le_add_of_nonneg_left hn)
      · simpa [g,hd] using div_nonneg cap hm'.le
    · by_cases hd : D w
      · simp [correct w hd he',he']
      · simp [g,hd,he']
  have ha := expect_le_expect (s := univ) fun w _ ↦ point w
  rw [expect_add_distrib,← mul_expect] at ha
  have hk := ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left err (div_nonneg cap hm'.le)))
  refine (rank_gap_le π g Q e hm hp hc he).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hk le_rfl) hm'.le).trans_eq ?_)
  change m * ((𝔼 w, g w * energy (Q w) (x w)) + capacity I J / m * η + allowance e) =
    m * ((𝔼 w, g w * energy (Q w) (x w)) + allowance e) + capacity I J * η
  field_simp
  ring

end Proofs.BeeKEM.Security.Pool
