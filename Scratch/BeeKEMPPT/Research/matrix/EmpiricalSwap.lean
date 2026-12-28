import Scratch.BeeKEMPPT.Research.matrix.EmpiricalDomination

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor.Product
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]

def slice (F : (∀ j, V j) → ℝ) (i : I) (y : Others V i) (v : V i) :=
  F ((Equiv.piSplitAt i V).symm (v,y))

def outside (σ : Weights V) (i : I) (y : Others V i) :=
  ∏ j : {j // j ≠ i}, σ j (y j)

theorem disintegrate (σ : Weights V) (F : (∀ j, V j) → ℝ) (i : I) :
    integral σ F = ∑ y, outside σ i y * ∑ v, σ i v * slice F i y v := by
  let E := (Equiv.piSplitAt i V).trans (Equiv.prodComm _ _)
  refine (Fintype.sum_equiv E _
    (fun z ↦ outside σ i z.1 * (σ i z.2 * slice F i z.1 z.2)) (fun x ↦ ?_)).trans ?_
  · have hx : slice F i (rest i x) (x i) = F x :=
      congrArg F ((Equiv.piSplitAt i V).symm_apply_apply x)
    change tensor σ x * F x = outside σ i (rest i x) * (σ i (x i) * slice F i (rest i x) (x i))
    rw [hx, ← mul_assoc, tensor, ← prod_erase_mul _ _ (mem_univ i)]
    rw [prod_subtype (p := fun j ↦ j ≠ i) _ (by intro; simp)]
    rfl
  · rw [← univ_product_univ, sum_product]
    simp only [mul_sum]

def mix (σ τ : Weights V) (s : Finset I) : Weights V :=
  fun i ↦ if i ∈ s then τ i else σ i

omit [∀ i, Fintype (V i)] in
private theorem outside_mix (σ τ : Weights V) (s : Finset I) (i : I) (y : Others V i) :
    outside (mix σ τ (insert i s)) i y = outside (mix σ τ s) i y := by
  refine prod_congr rfl fun j _ ↦ ?_
  simp [mix, j.property]

omit [Fintype I] [∀ i, Fintype (V i)] in
private theorem mix_preserves (σ τ : Weights V) (s : Finset I)
    {P : ∀ i, (V i → ℝ) → Prop} (hσ : ∀ i, P i (σ i)) (hτ : ∀ i, P i (τ i)) (i : I) :
    P i (mix σ τ s i) := by
  unfold mix
  split
  · exact hτ i
  · exact hσ i

omit [∀ i, Fintype (V i)] in
private theorem mix_ends (σ τ : Weights V) :
    mix σ τ ∅ = σ ∧ mix σ τ univ = τ := by constructor <;> funext i <;> simp [mix]

theorem dominate_slices (α β : Weights V) (W : (∀ j, V j) → ℝ)
    (ha : ∀ i v, 0 ≤ α i v) (hb : ∀ i v, 0 ≤ β i v)
    (le : ∀ i y, (∑ v, α i v * slice W i y v) ≤ ∑ v, β i v * slice W i y v) :
    integral α W ≤ integral β W := by
  suffices aux : ∀ s, integral α W ≤ integral (mix α β s) W by
    simpa only [(mix_ends α β).2] using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [(mix_ends α β).1]
  | @insert i s hi ih =>
    refine ih.trans ?_
    rw [disintegrate _ _ i, disintegrate (mix α β (insert i s)) _ i]
    refine sum_le_sum fun y _ ↦ ?_
    rw [outside_mix]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · simpa only [mix, mem_insert_self, ite_true, ite_eq_right hi] using le i y
    · exact prod_nonneg fun j _ ↦ mix_preserves α β s
        (P := fun k v ↦ ∀ x, 0 ≤ v x) ha hb j (y j)

theorem abs_mass (σ : Weights V) (h : ∀ i, ∑ v, |σ i v| ≤ 1) :
    ∑ x, |tensor σ x| ≤ 1 := by
  simp only [tensor, abs_prod]
  rw [← Fintype.prod_sum (fun i v ↦ |σ i v|)]
  refine (prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun i _ ↦ h i)).trans_eq ?_
  exact prod_const_one

theorem abs_integral (σ : Weights V) (F : (∀ j, V j) → ℝ)
    (h : ∀ i, ∑ v, |σ i v| ≤ 1) (hF : ∀ x, |F x| ≤ 1) :
    |integral σ F| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (abs_mass σ h))
  refine sum_le_sum fun x _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF x)

private theorem one_distance (σ τ : Weights V) (F : (∀ j, V j) → ℝ)
    (hs : ∀ i, ∑ v, |σ i v| ≤ 1) (ht : ∀ i, ∑ v, |τ i v| ≤ 1)
    (hF : ∀ x, |F x| ≤ 1) (s : Finset I) (i : I) (hi : i ∉ s) :
    |integral (mix σ τ (insert i s)) F - integral (mix σ τ s) F| ≤ distance τ σ i := by
  have other : ∑ y, |outside (mix σ τ s) i y| ≤ 1 :=
    abs_mass (V := fun j : {j // j ≠ i} ↦ V j) (fun j ↦ mix σ τ s j)
      (fun j ↦ mix_preserves σ τ s (P := fun _ q ↦ ∑ x, |q x| ≤ 1) hs ht j)
  rw [disintegrate _ _ i, disintegrate (mix σ τ s) _ i, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left
    (show 0 ≤ distance τ σ i from sum_nonneg fun _ _ ↦ abs_nonneg _) other)
  rw [sum_mul]
  refine sum_le_sum fun y _ ↦ ?_
  rw [outside_mix, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [mix, mem_insert_self, ite_true, ite_eq_right hi]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF _)

theorem contract (σ τ : Weights V) (F : (∀ j, V j) → ℝ)
    (hs : ∀ i, ∑ v, |σ i v| ≤ 1) (ht : ∀ i, ∑ v, |τ i v| ≤ 1)
    (hF : ∀ x, |F x| ≤ 1) :
    |integral τ F - integral σ F| ≤ ∑ i, distance τ σ i := by
  suffices aux : ∀ s, |integral (mix σ τ s) F - integral σ F| ≤ ∑ i ∈ s, distance τ σ i by
    simpa only [(mix_ends σ τ).2] using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [(mix_ends σ τ).1]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (abs_sub_le _ (integral (mix σ τ s) F) _).trans
      (add_le_add (one_distance σ τ F hs ht hF s i hi) ih)

end Proofs.BeeKEM.Security.SignedAnchor.Product
