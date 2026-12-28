import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.WalshFiber

open Finset

variable {J Ω : Type*} [Fintype J] [Fintype Ω] [DecidableEq J] [DecidableEq Ω]

theorem zero_mem (v : Ω → J → ℝ) (S : Finset Ω) (hs : S.Nonempty)
    (hu : ∀ w j, |v w j| = 1) (hz : ∀ j, ∑ w, v w j = 0)
    (ho : ∀ i j, ∑ w, v w i * v w j = if i = j then (Fintype.card Ω : ℝ) else 0)
    (ha : 2 * Fintype.card J * (univ.filter (fun w ↦ w ∉ S)).card < Fintype.card Ω) :
    (0 : J → ℝ) ∈ convexHull ℝ (v '' (S : Set Ω)) := by
  by_contra bad
  obtain ⟨f, u, hzero, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull _ _) ((S.finite_toSet.image v).isClosed_convexHull ℝ) bad
  rw [map_zero] at hzero
  let a (j : J) := f (Pi.single j 1)
  let F (w : Ω) := ∑ j, a j * v w j
  let A := ∑ j, |a j|
  have pos (w : Ω) (hw : w ∈ S) : 0 < F w := by
    have hvec : v w = ∑ j, v w j • (Pi.single j 1 : J → ℝ) := by
      funext i
      simp [Pi.single_apply]
    have h := hzero.trans (hf (v w) (subset_convexHull ℝ _ ⟨w, hw, rfl⟩))
    rw [hvec, map_sum] at h
    simpa only [map_smul, smul_eq_mul, mul_comm, a, F] using h
  have bound (w : Ω) : |F w| ≤ A := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun j _ ↦ by simp [abs_mul, hu]
  have hA : 0 < A := by
    obtain ⟨w, hw⟩ := hs
    exact (pos w hw).trans_le ((le_abs_self _).trans (bound w))
  have sumF : ∑ w, F w = 0 := by
    unfold F
    rw [sum_comm]
    simp [← mul_sum, hz]
  let B := univ.filter (fun w ↦ w ∉ S)
  have upper : ∑ w, |F w| ≤ (B.card : ℝ) * (2 * A) := by
    calc
      _ ≤ ∑ w, (F w + if w ∉ S then 2 * A else 0) := by
        apply sum_le_sum
        intro w _
        by_cases hw : w ∈ S
        · simp [hw, abs_of_pos (pos w hw)]
        · rw [ite_eq_left hw]
          linarith [bound w, neg_le_abs (F w)]
      _ = _ := by rw [sum_add_distrib, sumF, zero_add, ← sum_filter, sum_const, nsmul_eq_mul]
  have lower (i : J) : (Fintype.card Ω : ℝ) * |a i| ≤ ∑ w, |F w| := by
    have coeff : ∑ w, F w * v w i = a i * Fintype.card Ω := by
      unfold F
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      simp [← mul_sum, ho]
    rw [mul_comm, ← Nat.abs_cast (R := ℝ) (Fintype.card Ω), ← abs_mul, ← coeff]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ ↦ by simp [abs_mul, hu])
  have both := sum_le_sum (s := univ) fun i _ ↦ (lower i).trans upper
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at both
  have cast : 2 * (Fintype.card J : ℝ) * B.card < Fintype.card Ω := by exact_mod_cast ha
  change (Fintype.card Ω : ℝ) * A ≤ _ at both
  linarith only [both, mul_lt_mul_of_pos_right cast hA]

variable {I : Type*} [Fintype I] [DecidableEq I]

private def letter (T : Finset I) (i : I) (b : Bool) : ℝ :=
  if i ∈ T then if b then 1 else -1 else 1

def chi (T : Finset I) (w : I → Bool) : ℝ := ∏ i, letter T i (w i)

theorem abs_chi (T : Finset I) (w : I → Bool) : |chi T w| = 1 := by
  rw [chi, Finset.abs_prod]
  apply prod_eq_one
  intro i _
  by_cases hi : i ∈ T <;> cases h : w i <;> simp [letter, hi]

theorem total (T : Finset I) (ht : T.Nonempty) : ∑ w : I → Bool, chi T w = 0 := by
  obtain ⟨i, hi⟩ := ht
  unfold chi
  rw [← Fintype.prod_sum (letter T)]
  exact prod_eq_zero (mem_univ i) (by simp [letter, hi])

theorem orthogonal (T U : Finset I) :
    ∑ w : I → Bool, chi T w * chi U w =
      if T = U then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : T = U
  · subst U
    have eq (w : I → Bool) : chi T w * chi T w = 1 := by
      rw [← sq, ← sq_abs, abs_chi, one_pow]
    simp [eq]
  · rw [ite_eq_right h]
    have bad : ¬∀ i, i ∈ T ↔ i ∈ U := fun htu ↦ h (Finset.ext htu)
    push Not at bad
    obtain ⟨i, hi⟩ := bad
    unfold chi
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j b ↦ letter T j b * letter U j b)]
    apply prod_eq_zero (mem_univ i)
    by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;> simp_all [letter]

theorem balanced (T : J → Finset I) (hne : ∀ j, (T j).Nonempty)
    (hinj : Function.Injective T) (S : Finset (I → Bool)) (hs : S.Nonempty)
    (ha : 2 * Fintype.card J * (univ.filter (fun w ↦ w ∉ S)).card <
      Fintype.card (I → Bool)) :
    (0 : J → ℝ) ∈ convexHull ℝ ((fun w j ↦ chi (T j) w) '' (S : Set (I → Bool))) := by
  refine zero_mem _ _ hs (fun w j ↦ abs_chi _ _) (fun j ↦ total _ (hne j)) ?_ ha
  intro i j
  simpa only [hinj.eq_iff] using orthogonal (T i) (T j)

theorem weights (T : J → Finset I) (hne : ∀ j, (T j).Nonempty)
    (hinj : Function.Injective T) (S : Finset (I → Bool)) (hs : S.Nonempty)
    (ha : 2 * Fintype.card J * (univ.filter (fun w ↦ w ∉ S)).card <
      Fintype.card (I → Bool)) :
    ∃ (B : Finset S) (p : S → ℝ), (∀ w ∈ B, 0 ≤ p w) ∧
      ∑ w ∈ B, p w = 1 ∧ ∀ j, ∑ w ∈ B, p w * chi (T j) w.val = 0 := by
  let V := fun w : S ↦ fun j ↦ chi (T j) w.val
  have eq : (fun w j ↦ chi (T j) w) '' (S : Set (I → Bool)) = Set.range V := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.property, rfl⟩
  have bal := balanced T hne hinj S hs ha
  rw [eq, convexHull_range_eq_exists_affineCombination] at bal
  obtain ⟨B, p, hp, h1, h0⟩ := bal
  rw [affineCombination_eq_linear_combination _ _ _ h1] at h0
  refine ⟨B, p, hp, h1, ?_⟩
  intro j
  simpa only [V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    using congrFun h0 j

#print axioms weights

end Proofs.BeeKEM.Security.WalshFiber
