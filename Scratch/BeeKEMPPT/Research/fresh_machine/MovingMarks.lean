module

public import Scratch.BeeKEMPPT.Research.fresh_machine.MovingRead

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {X : Type} [Fintype X]

structure Advancing (n : ℕ) (grade : X → ℝ) (μ : ℕ → X → ℝ)
    (pair : ℕ → X × X → ℝ) : Prop where
  law : ∀ i ≤ n, Dist (μ i)
  nn : ∀ i < n, ∀ z, 0 ≤ pair i z
  left : ∀ i < n, ∀ f : X → ℝ, meanOf (pair i) (fun z ↦ f z.1) = meanOf (μ i) f
  right : ∀ i < n, ∀ f : X → ℝ, meanOf (pair i) (fun z ↦ f z.2) = meanOf (μ (i+1)) f
  advance : ∀ i < n, ∀ z, 0 < pair i z → z.1 ≠ z.2 → grade z.1 + 1 ≤ grade z.2

theorem mass_range {μ : X → ℝ} (law : Dist μ) {f : X → ℝ} {v : ℝ}
    (h : ∀ x, f x ∈ Set.Icc (0:ℝ) v) :
    meanOf μ f ∈ Set.Icc (0:ℝ) v := by
  refine ⟨sum_nonneg fun x _ ↦ mul_nonneg (law.1 _) (h x).1,?_⟩
  have a := sum_le_sum (s := univ) fun x _ ↦ mul_le_mul_of_nonneg_left (h x).2 (law.1 x)
  rwa [← sum_mul,law.2,one_mul] at a

theorem advancing_step {n i : ℕ} {grade : X → ℝ} {μ : ℕ → X → ℝ}
    {pair : ℕ → X × X → ℝ} (law : Advancing n grade μ pair)
    {f : X → ℝ} (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hi : i < n) :
    |meanOf (μ (i+1)) f - meanOf (μ i) f| ≤
      meanOf (μ (i+1)) grade - meanOf (μ i) grade := by
  rw [← law.left i hi f,← law.right i hi f,← law.left i hi grade,← law.right i hi grade]
  unfold meanOf
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  simp only [← mul_sub,abs_mul,abs_of_nonneg (law.nn i hi z)]
  rcases (law.nn i hi z).eq_or_lt with e|e
  · simp [← e]
  refine mul_le_mul_of_nonneg_left ?_ e.le
  by_cases a : z.1 = z.2
  · simp [a]
  · rw [abs_sub_le_iff]
    constructor <;> linarith [law.advance i hi z e a,(h z.1).1,(h z.1).2,(h z.2).1,(h z.2).2]

theorem moving_event {n V : ℕ} {grade : X → ℝ} {μ : ℕ → X → ℝ}
    {pair : ℕ → X × X → ℝ} (law : Advancing n grade μ pair)
    (bound : ∀ x, grade x ∈ Set.Icc (0:ℝ) V)
    {f : X → ℝ} (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Slow n V (fun i ↦ meanOf (μ i) f) := by
  refine ⟨fun i hi ↦ mass_range (law.law _ hi.le) h,?_⟩
  have a := sum_le_sum (s := range n) fun i hi ↦ advancing_step law h (mem_range.mp hi)
  rw [sum_range_sub (fun i ↦ meanOf (μ i) grade)] at a
  exact a.trans ((sub_le_self _ (mass_range (law.law 0 (Nat.zero_le _)) bound).1).trans
    (mass_range (law.law n le_rfl) bound).2)

theorem moving_bits {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {μ : ℕ → Finset J → ℝ} {pair : ℕ → Finset J × Finset J → ℝ}
    (law : ∀ i ≤ n, Dist (μ i))
    (nn : ∀ i < n, ∀ z, 0 ≤ pair i z)
    (left : ∀ i < n, ∀ f : Finset J → ℝ, meanOf (pair i) (fun z ↦ f z.1) = meanOf (μ i) f)
    (right : ∀ i < n, ∀ f : Finset J → ℝ, meanOf (pair i) (fun z ↦ f z.2) = meanOf (μ (i+1)) f)
    (keep : ∀ i < n, ∀ z, 0 < pair i z → z.1 ⊆ z.2) (a : Finset J) :
    Slow n (Fintype.card J) (fun i ↦ μ i a) := by
  let f : Finset J → ℝ := fun b ↦ if b = a then 1 else 0
  have z : Advancing n (fun s ↦ s.card) μ pair := by
    refine ⟨law,nn,left,right,?_⟩
    intro i hi t pos neq
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨keep i hi t pos,neq⟩)
    exact_mod_cast Nat.succ_le_of_lt lt
  have b (s : Finset J) : (s.card : ℝ) ∈ Set.Icc (0:ℝ) (Fintype.card J) :=
    ⟨by positivity,Nat.cast_le.mpr (card_le_univ s)⟩
  have h (s : Finset J) : f s ∈ Set.Icc (0:ℝ) 1 := by
    unfold f
    split <;> constructor <;> norm_num
  simpa [meanOf,f] using moving_event z b h

end
end BeeKEM.GateFlow
