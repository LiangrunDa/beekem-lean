module

public import Scratch.BeeKEMPPT.Research.fresh_machine.CountGrid
public import Scratch.BeeKEMPPT.Research.fresh_machine.SuffixAdvice

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {K J : Type}

def Between (q : ℕ) (x y : K → ℝ) :=
  ∀ k, 0 ≤ y k ∧ y k ≤ x k ∧ x k ≤ factor q * y k

def unpack {B q : ℕ} (d : K → Bucket B q) (k : K) := numeral (d k) / 2^B

theorem quantize {B q : ℕ} (hq : 0 < q) (x : K → ℝ)
    (hi : ∀ k, x k ≤ 1) (lo : ∀ k, x k = 0 ∨ 1/(2:ℝ)^B ≤ x k) :
    ∃ d : K → Bucket B q, Between q x (unpack d) := by
  have p : (0:ℝ) < 2^B := by positivity
  have a (k : K) := bucket_exists (b := B) (x := x k * 2^B) hq
    (by rcases lo k with l|l
        · exact Or.inl (by rw [l,zero_mul])
        · exact Or.inr ((div_le_iff₀ p).mp l))
    (by simpa using mul_le_mul_of_nonneg_right (hi k) p.le)
  obtain ⟨d,h⟩ := Classical.skolem.mp a
  refine ⟨d,fun k ↦ ?_⟩
  unfold unpack
  rw [← mul_div_assoc]
  exact ⟨div_nonneg (numeral_nn _) p.le,(div_le_iff₀ p).mpr (h k).1,
    (le_div_iff₀ p).mpr (h k).2⟩

variable [Fintype K] [Fintype J]

def marksWeight (u : J → K → ℝ) (x : K → ℝ) (j : J) := ∑ k, u j k * x k

omit [Fintype J] in
theorem linear_between {q : ℕ} {x y : K → ℝ} (b : Between q x y)
    (u : J → K → ℝ) (h : ∀ j k, 0 ≤ u j k) :
    Between q (marksWeight u x) (marksWeight u y) := by
  intro j
  unfold marksWeight
  rw [mul_sum]
  refine ⟨sum_nonneg fun k _ ↦ mul_nonneg (h j k) (b k).1,
    sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (b k).2.1 (h j k),
    sum_le_sum fun k _ ↦ ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b k).2.2 (h j k)

def normalized (x f : J → ℝ) (v : ℝ) :=
  if ∑ j, x j = 0 then v else (∑ j, x j * f j) / ∑ j, x j

theorem normalized_eq (x f : J → ℝ) (v : ℝ) (h : (∑ j, x j) ≠ 0) :
    (∑ j, x j) * normalized x f v = ∑ j, x j * f j := by
  rw [normalized,ite_eq_right h,mul_div_cancel₀ _ h]

theorem normalized_bound (x f : J → ℝ) (v : ℝ) (nn : ∀ j, 0 ≤ x j)
    (hf : ∀ j, |f j| ≤ 1) (hv : |v| ≤ 1) : |normalized x f v| ≤ 1 := by
  by_cases z : ∑ j, x j = 0
  · simpa [normalized,z] using hv
  have p := lt_of_le_of_ne (sum_nonneg (s := univ) fun j _ ↦ nn j) (Ne.symm z)
  rw [normalized,ite_eq_right z,abs_div,abs_of_pos p,div_le_iff₀ p,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul,abs_of_nonneg (nn j)]
  exact mul_le_of_le_one_right (nn j) (hf j)

theorem normalized_change {q : ℕ} {x y : J → ℝ} (b : Between q x y)
    {d : ℝ} (hd : 0 ≤ d) (f g : J → ℝ) (v : ℝ) (hv : |v| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    (near : ∀ j, |f j - g j| ≤ d) :
    |normalized x f v - normalized y g v| ≤ d + 2/q := by
  have p := sum_nonneg (s := univ) fun j _ ↦ (b j).1
  have r := sum_le_sum (s := univ) fun j _ ↦ (b j).2.1
  have t := sum_le_sum (s := univ) fun j _ ↦ (b j).2.2
  rw [← mul_sum,factor] at t
  rcases p.eq_or_lt with z|z
  · have a : ∑ j, x j = 0 := by rw [← z,mul_zero] at t; linarith
    simp only [normalized,ite_eq_left a,ite_eq_left z.symm,sub_self,abs_zero]
    positivity
  have u := z.trans_le r
  have bnd := normalized_bound y g v (fun j ↦ (b j).1) hg hv
  let c := normalized y g v
  have ident : (∑ j, x j) * (normalized x f v - c) =
      ∑ j, (x j*(f j-g j) + (x j-y j)*(g j-c)) := by
    rw [mul_sub,normalized_eq _ _ _ u.ne']
    simp only [sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul]
    unfold c
    rw [normalized_eq _ _ _ z.ne']
    ring
  have bound (j : J) : |x j*(f j-g j)+(x j-y j)*(g j-c)| ≤ x j*d + (x j-y j)*2 := by
    have e : |g j-c| ≤ 2 := (abs_sub _ _).trans (by linarith [hg j])
    have l : 0 ≤ x j-y j := sub_nonneg.mpr (b j).2.1
    have m := (b j).1.trans (b j).2.1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg m,abs_of_nonneg l]
    exact add_le_add (mul_le_mul_of_nonneg_left (near j) m) (mul_le_mul_of_nonneg_left e l)
  rw [← mul_le_mul_iff_right₀ u,← abs_of_pos u,← abs_mul,abs_of_pos u,ident]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ ↦ bound j)).trans ?_)
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib]
  simp only [div_eq_mul_inv] at t ⊢
  linarith [mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (q:ℝ)⁻¹)]

end
end BeeKEM.GateFlow
