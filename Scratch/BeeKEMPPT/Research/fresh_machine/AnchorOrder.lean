module

public import Scratch.BeeKEMPPT.Research.fresh_machine.AnchorRead

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real Function

noncomputable section

variable {L E A : Type} [LinearOrder L] [Fintype L] [Fintype E]

theorem update_total (f : (L → E) → ℝ) (i : L) :
    (∑ k, ∑ e, f (update k i e)) = Fintype.card E * ∑ k, f k := by
  let v : (L → E) × E → (L → E) × E := fun z ↦ (update z.1 i z.2,z.1 i)
  have h : Involutive v := by
    rintro ⟨k,e⟩
    simp [v,update_self,update_idem,update_eq_self]
  have a := Equiv.sum_comp (Involutive.toPerm v h) (fun z : (L → E) × E ↦ f z.1)
  change (∑ z : (L → E) × E, f (update z.1 i z.2)) = ∑ z : (L → E) × E, f z.1 at a
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using a

omit [Fintype L] [Fintype E] in
def OrderedTables (g : L → (L → E) → A) : Prop :=
  ∀ j i, j < i → ∀ k e, g j (update k i e) = g j k

theorem product_mass (g : L → (L → E) → A) (v : L → A → ℝ)
    (prior : OrderedTables g)
    (each : ∀ i k, ∑ e, v i (g i (update k i e)) = 1)
    (s : Finset L) :
    (Fintype.card E : ℝ)^s.card * (∑ k, ∏ i ∈ s, v i (g i k)) =
      (Fintype.card E : ℝ)^(Fintype.card L) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s lt ih =>
    have hi : i ∉ s := fun u ↦ (lt_irrefl i) (lt i u)
    have eq : Fintype.card E * (∑ k, ∏ j ∈ insert i s, v j (g j k)) =
        ∑ k, ∏ j ∈ s, v j (g j k) := by
      rw [← update_total (fun k ↦ ∏ j ∈ insert i s, v j (g j k)) i]
      refine sum_congr rfl fun k _ ↦ ?_
      have u (e : E) : (∏ j ∈ insert i s, v j (g j (update k i e))) =
          v i (g i (update k i e)) * ∏ j ∈ s, v j (g j k) := by
        rw [prod_insert hi]
        refine congrArg (_ * ·) (prod_congr rfl ?_)
        intro j hj
        rw [prior j i (lt j hj)]
      simp_rw [u]
      rw [← sum_mul,each,one_mul]
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,eq,ih]

theorem product_law [Nonempty E] (g : L → (L → E) → A) (v : L → A → ℝ)
    (prior : OrderedTables g)
    (each : ∀ i k, ∑ e, v i (g i (update k i e)) = 1)
    (nn : ∀ i a, 0 ≤ v i a) : Dist (fun k ↦ ∏ i, v i (g i k)) := by
  refine ⟨fun k ↦ prod_nonneg (fun _ _ ↦ nn _ _),?_⟩
  apply mul_left_cancel₀ (show (Fintype.card E : ℝ)^(Fintype.card L) ≠ 0 by positivity)
  rw [mul_one]
  simpa only [card_univ] using product_mass g v prior each univ

theorem smoothed_law [Nonempty E] (g : L → (L → E) → A) (v : L → A → ℝ)
    (prior : OrderedTables g)
    (each : ∀ i k, ∑ e, v i (g i (update k i e)) = 1)
    (nn : ∀ i a, 0 ≤ v i a) {γ : ℝ} (hg : 0 < γ) :
    Dist (smoothing g v (Fintype.card E) γ) := by
  have hd : 1 ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
  apply product_law g (fun i a ↦ blend (Fintype.card E) γ (v i a)) prior _
    (fun i a ↦ (blend_pos hd hg (nn i a)).le)
  intro i k
  have u := zero_lt_one.trans_le hd
  simp only [blend,div_eq_mul_inv,← sum_mul,sum_add_distrib,each,sum_const,card_univ,
    nsmul_eq_mul]
  rw [mul_assoc (Fintype.card E : ℝ),← div_eq_mul_inv γ,mul_div_cancel₀ _ u.ne',mul_inv_cancel₀ (by positivity)]

end
end BeeKEM.GateFlow
