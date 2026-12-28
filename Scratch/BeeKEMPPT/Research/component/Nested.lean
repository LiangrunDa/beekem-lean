import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

noncomputable section

namespace BeeKEM.Nested

variable {ι : Type*} {L : ℝ} {K : (ι → ℝ) → Prop}
    {F : (ι → ℝ) → ℝ} {x y u v : ι → ℝ} {j : ι}

def SupBound (F : (ι → ℝ) → ℝ) (K : (ι → ℝ) → Prop) (L : ℝ) : Prop :=
  ∀ {x y : ι → ℝ} {r : ℝ}, K x → K y → (∀ i, |x i - y i| ≤ r) → |F x - F y| ≤ L * r

def slope (F : (ι → ℝ) → ℝ) (u v : ι → ℝ) (j : ι) : ℝ :=
  (F u - F v) / (u j - v j)

theorem bounded_slope (hL : 0 ≤ L) (hF : SupBound F K L) (hu : K u) (hv : K v)
    (peak : ∀ i, |u i - v i| ≤ |u j - v j|) :
    |slope F u v j| ≤ L ∧ slope F u v j * (u j - v j) = F u - F v := by
  have h := hF hu hv peak
  unfold slope
  by_cases e : u j - v j = 0
  · rw [e, abs_zero, mul_zero] at h
    have eq := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    simpa [e, eq] using hL
  · rw [abs_div]
    exact ⟨(div_le_iff₀ (abs_pos.mpr e)).mpr h, div_mul_cancel₀ _ e⟩

theorem one_coordinate (hL : 0 ≤ L) (hF : SupBound F K L)
    (hx : K x) (hy : K y) (hu : K u) (hv : K v)
    (peak : ∀ i, |u i - v i| ≤ |u j - v j|) {a b : ℝ}
    (hxu : ∀ i, |x i - u i| ≤ a) (hyv : ∀ i, |y i - v i| ≤ b) :
    |(F x - F y) - slope F u v j * (x j - y j)| ≤ 2 * L * (a + b) := by
  obtain ⟨hs, eq⟩ := bounded_slope hL hF hu hv peak
  have ex : |slope F u v j * (x j - u j)| ≤ L * a := by
    rw [abs_mul]
    exact mul_le_mul hs (hxu j) (abs_nonneg _) hL
  have ey : |slope F u v j * (y j - v j)| ≤ L * b := by
    rw [abs_mul]
    exact mul_le_mul hs (hyv j) (abs_nonneg _) hL
  obtain ⟨l₁, r₁⟩ := abs_le.mp (hF hx hu hxu)
  obtain ⟨l₂, r₂⟩ := abs_le.mp (hF hy hv hyv)
  obtain ⟨l₃, r₃⟩ := abs_le.mp ex
  obtain ⟨l₄, r₄⟩ := abs_le.mp ey
  apply abs_le.mpr
  constructor <;> linarith

theorem clip_bound (i k : ι) :
    SupBound (fun x ↦ max (-x i) (min (x i) (x k))) (fun _ ↦ True) 1 := by
  intro x y r _ _ h
  rw [one_mul]
  have aux (a b : ι → ℝ) (e : ∀ i, |a i - b i| ≤ r) :
      max (-a i) (min (a i) (a k)) ≤ max (-b i) (min (b i) (b k)) + r := by
    obtain ⟨l, u⟩ := abs_le.mp (e i)
    have t := (abs_le.mp (e k)).2
    have m : min (a i) (a k) ≤ min (b i) (b k) + r := by
      rcases le_total (b i) (b k) with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (a i) (a k)]
      · rw [min_eq_right h]
        linarith [min_le_right (a i) (a k)]
    apply max_le
    · linarith [le_max_left (-b i) (min (b i) (b k))]
    · linarith [le_max_right (-b i) (min (b i) (b k))]
  have rev : ∀ i, |y i - x i| ≤ r := fun i ↦ (abs_sub_comm _ _).trans_le (h i)
  apply abs_le.mpr
  constructor <;> linarith [aux x y h, aux y x rev]

end BeeKEM.Nested

end

#print axioms BeeKEM.Nested.bounded_slope
#print axioms BeeKEM.Nested.one_coordinate
#print axioms BeeKEM.Nested.clip_bound
