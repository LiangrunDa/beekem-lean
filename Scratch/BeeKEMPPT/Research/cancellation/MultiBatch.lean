import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BeeKEM.MultiBatch

noncomputable section

def pm (p : ℝ) (n k : ℕ) : ℝ :=
  p^k * (1-p)^(n-k) * (n.choose k : ℝ)

def avg (p : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), pm p n k * f k

lemma const_avg (p r : ℝ) (n : ℕ) : avg p n (fun _ ↦ r) = r := by
  rw [avg, ← Finset.sum_mul]
  have e := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring, one_pow] at e
  unfold pm
  rw [← e, one_mul]

lemma avg_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) : avg p n f ≤ avg p n g := by
  apply Finset.sum_le_sum
  intro i _
  have h' := sub_nonneg.mpr hp'
  apply mul_le_mul_of_nonneg_left (h i)
  unfold pm
  positivity

lemma avg_cmul (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg p n (fun i ↦ c * f i) = c * avg p n f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma avg_sub (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avg p n (fun i ↦ f i - g i) = avg p n f - avg p n g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

lemma avg_swap (a p : ℝ) (m n : ℕ) (f : ℕ → ℕ → ℝ) :
    avg a m (fun b ↦ avg p n (fun y ↦ f b y)) =
      avg p n (fun y ↦ avg a m (fun b ↦ f b y)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem shifted_count (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg p (n+1) (fun y ↦ (y : ℝ) * f y) =
      ((n : ℝ)+1) * p * avg p n (fun y ↦ f (y+1)) := by
  rw [avg, Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero,
    avg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc := congrArg (fun v : ℕ ↦ (v : ℝ)) (Nat.add_one_mul_choose_eq n i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
  simp only [pm, Nat.succ_sub_succ, Nat.cast_succ, pow_succ p]
  calc
    _ = p^i * p * (1-p)^(n-i) * ((↑((n+1).choose (i+1)) : ℝ) * (↑i+1)) *
          f (i+1) := by ring
    _ = _ := by rw [← hc]; ring

private lemma clip (x : ℕ) (u b : ℝ) (hb : 0 ≤ b) :
    (x : ℝ) * min u (b / x) = min (u*x) b := by
  by_cases hx : x = 0
  · simp [hx, min_eq_left hb]
  have hx' : 0 < (x : ℝ) := by positivity
  rw [show u = u * (x : ℝ) / x from (mul_div_cancel_right₀ _ hx'.ne').symm,
    min_div_div_right hx'.le, mul_div_cancel₀ _ hx'.ne']
  rw [div_mul_cancel₀ _ hx'.ne']

theorem shifted_clip (p u b : ℝ) (n : ℕ) (hb : 0 ≤ b) :
    avg p (n+1) (fun y ↦ min (u*y) b) =
      ((n : ℝ)+1) * p * avg p n (fun y ↦ min u (b / ((y : ℝ)+1))) := by
  have h := shifted_count p n (fun y ↦ min u (b / y))
  simp only [clip _ _ _ hb, Nat.cast_succ] at h
  exact h

def direct (a p u d : ℝ) (n : ℕ) : ℝ :=
  avg a (n+1) fun b ↦ avg p n fun y ↦ min u (((b : ℝ)+d) / ((y : ℝ)+1))

def reverseGate (a p u : ℝ) (n : ℕ) : ℝ :=
  avg p (n+1) fun y ↦ avg a n fun b ↦ min 1 (u * (y : ℝ) / ((b : ℝ)+1))

def mass (a p u d : ℝ) (n : ℕ) : ℝ :=
  avg a (n+1) fun b ↦ avg p (n+1) fun y ↦ min (u * (y : ℝ)) ((b : ℝ)+d)

theorem direct_mass (a p u d : ℝ) (n : ℕ) (hd : 0 ≤ d) :
    mass a p u d n = ((n : ℝ)+1) * p * direct a p u d n := by
  unfold mass direct
  rw [← avg_cmul]
  congr 1
  funext b
  exact shifted_clip _ _ _ _ (by positivity)

theorem reverse_mass (a p u : ℝ) (n : ℕ) (hu : 0 ≤ u) :
    mass a p u 0 n = ((n : ℝ)+1) * a * reverseGate a p u n := by
  unfold mass reverseGate
  rw [avg_swap, ← avg_cmul]
  congr 1
  funext y
  have h := shifted_clip a 1 (u * (y : ℝ)) n (by positivity)
  simpa only [add_zero, one_mul, min_comm] using h

theorem exact_reverse (a p u : ℝ) (n : ℕ) (hu : 0 ≤ u) :
    p * direct a p u 0 n = a * reverseGate a p u n := by
  apply mul_left_cancel₀ (by positivity : ((n : ℝ)+1) ≠ 0)
  rw [← mul_assoc, ← mul_assoc, ← direct_mass _ _ _ _ _ le_rfl, reverse_mass _ _ _ _ hu]

variable {a p u d : ℝ}

private theorem mass_delta (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (u : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ mass a p u d n - mass a p u 0 n ∧
    mass a p u d n - mass a p u 0 n ≤ d := by
  unfold mass
  constructor
  · apply sub_nonneg.mpr
    apply avg_mono ha ha'
    intro b
    apply avg_mono hp hp'
    intro y
    exact min_le_min le_rfl (add_le_add_right hd _)
  · rw [← avg_sub]
    conv_rhs => rw [← const_avg a d (n+1)]
    apply avg_mono ha ha'
    intro b
    rw [← avg_sub]
    conv_rhs => rw [← const_avg p d (n+1)]
    apply avg_mono hp hp'
    intro y
    simp only [add_zero]
    rcases le_total (u * (y : ℝ)) b with h|h
    · rw [min_eq_left h]
      linarith [min_le_left (u * (y : ℝ)) ((b : ℝ)+d)]
    · rw [min_eq_right h]
      linarith [min_le_right (u * (y : ℝ)) ((b : ℝ)+d)]

theorem reverse_error (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ p * direct a p u d n - a * reverseGate a p u n ∧
      p * direct a p u d n - a * reverseGate a p u n ≤ d / ((n : ℝ)+1) := by
  have h := mass_delta ha ha' hp hp' u hd n
  rw [direct_mass _ _ _ _ _ hd, reverse_mass _ _ _ _ hu] at h
  have hn : 0 < (n : ℝ)+1 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith
  · rw [le_div_iff₀ hn]
    linarith

theorem only_one (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : 0 ≤ d) (n : ℕ) :
    p * direct a p u d n ≤ a * reverseGate a p 1 n + d / ((n : ℝ)+1) := by
  have h := (reverse_error ha ha' hp hp' hu hd n).2
  have h' : reverseGate a p u n ≤ reverseGate a p 1 n := by
    unfold reverseGate
    apply avg_mono hp hp'
    intro y
    apply avg_mono ha ha'
    intro b
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu' (by positivity)) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h' ha]

lemma first_moment (a : ℝ) (n : ℕ) :
    avg a (n+1) (fun b ↦ (b : ℝ)) = ((n : ℝ)+1)*a := by
  simpa only [mul_one, const_avg] using shifted_count a n (fun _ ↦ 1)

lemma slack_mean (a δ : ℝ) (n : ℕ) :
    avg a (n+1) (fun b ↦ δ * (b : ℝ) / ((n : ℝ)+1)) = δ * a := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  simp_rw [show ∀ b : ℕ, δ * (b : ℝ) / ((n : ℝ)+1) = (δ/((n : ℝ)+1)) * b from
    fun _ ↦ by ring]
  rw [avg_cmul, first_moment, ← mul_assoc, div_mul_cancel₀ _ hn]

variable {a₀ δ : ℝ}

theorem ordinary_slack (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha₀ : 0 ≤ a₀) (ha₀' : a₀ ≤ 1) (hδ : 0 ≤ δ) (n : ℕ)
    (v : ℕ → ℝ) (hv : ∀ b, 0 ≤ v b) :
    let D := avg a₀ (n+1) fun b ↦ p * direct a p (v b) (δ*b) n - a * reverseGate a p (v b) n
    0 ≤ D ∧ D ≤ δ * a₀ := by
  dsimp only
  constructor
  · rw [← const_avg a₀ 0 (n+1)]
    apply avg_mono ha₀ ha₀'
    intro b
    exact (reverse_error ha ha' hp hp' (hv b) (by positivity) n).1
  · conv_rhs => rw [← slack_mean a₀ δ n]
    apply avg_mono ha₀ ha₀'
    intro b
    exact (reverse_error ha ha' hp hp' (hv b) (by positivity) n).2

theorem ordinary_only_one (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha₀ : 0 ≤ a₀) (ha₀' : a₀ ≤ 1) (hδ : 0 ≤ δ) (n : ℕ)
    (v : ℕ → ℝ) (hv : ∀ b, 0 ≤ v b) (hv' : ∀ b, v b ≤ 1) :
    p * avg a₀ (n+1) (fun b ↦ direct a p (v b) (δ*b) n) ≤
      a * reverseGate a p 1 n + δ * a₀ := by
  rw [← sub_le_iff_le_add', ← avg_cmul]
  conv_lhs => rhs; rw [← const_avg a₀ (a * reverseGate a p 1 n) (n+1)]
  rw [← avg_sub]
  conv_rhs => rw [← slack_mean a₀ δ n]
  apply avg_mono ha₀ ha₀'
  intro b
  exact sub_le_iff_le_add'.mpr (only_one ha ha' hp hp' (hv b) (hv' b) (by positivity) n)

theorem filtered_propagate {w v q r t p₀ : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hrp : r ≤ p) (hq : q ≤ r + t*p₀)
    (hcap : w*p₀ ≤ a₀) (hs : w*p ≤ v*p + δ*a₀)
    (he : 0 ≤ δ*a₀) :
    w*q ≤ v*r + (t+δ)*a₀ := by
  have h : w*r ≤ v*r + δ*a₀ := by
    rcases le_total w v with h | h
    · exact (mul_le_mul_of_nonneg_right h hr).trans (le_add_of_nonneg_right he)
    · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hrp)]
  linarith [mul_le_mul_of_nonneg_left hq hw, mul_le_mul_of_nonneg_left hcap ht]

open scoped BigOperators

theorem entry_component {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {N : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha₀ : 0 ≤ a₀)
    (bad Z : Ω → ℝ) (hb : ∀ ω, bad ω ≤ 1)
    (hZ : ∀ ω, 0 < bad ω → N*δ*a₀-1 ≤ Z ω)
    (hvar : 𝔼 ω, (Z ω)^2 ≤ 3*N*a₀) :
    a₀ * (𝔼 ω, bad ω) ≤ 12/(N*δ^2) := by
  have hd : 0 < N*δ^2 := by positivity
  rcases le_or_gt (N*δ*a₀) 2 with h | h
  · have he : (𝔼 ω, bad ω) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty (fun ω _ ↦ hb ω)
    apply (mul_le_of_le_one_right ha₀ he).trans
    rw [le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_right h hδ.le]
  have ha : 0 < N*a₀ := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hδ.le]
  have hpt (ω : Ω) : (N*δ*a₀)^2 * bad ω ≤ 4*(Z ω)^2 := by
    rcases le_or_gt (bad ω) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h0).trans (by positivity)
    have h1 : N*δ*a₀ ≤ 2 * Z ω := by linarith [hZ ω h0]
    have h2 := mul_le_of_le_one_right (sq_nonneg (N*δ*a₀)) (hb ω)
    linarith [sq_le_sq' (by linarith : -(2 * Z ω) ≤ N*δ*a₀) h1]
  have hsum := Finset.expect_le_expect (s := Finset.univ) (fun ω _ ↦ hpt ω)
  rw [← Finset.mul_expect, ← Finset.mul_expect] at hsum
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ ha
  linarith

end

end BeeKEM.MultiBatch

#print axioms BeeKEM.MultiBatch.exact_reverse
#print axioms BeeKEM.MultiBatch.reverse_error
#print axioms BeeKEM.MultiBatch.ordinary_slack
#print axioms BeeKEM.MultiBatch.ordinary_only_one
#print axioms BeeKEM.MultiBatch.filtered_propagate
#print axioms BeeKEM.MultiBatch.entry_component
