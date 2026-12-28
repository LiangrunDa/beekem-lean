import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Gram decomposition for the finite moment matrices in FOURIER.md, Section 3. -/

namespace LocalMoments

open scoped Matrix symmDiff

variable {ι : Type*} [Fintype ι]

/-- The nonzero entries partition the indices into signed rank-one blocks. -/
theorem gram_of_chain (M : Matrix ι ι ℝ)
    (hdiag : ∀ i, M i i = 1)
    (hsymm : ∀ i j, M i j = M j i)
    (hchain : ∀ i j k, M i j ≠ 0 → M j k ≠ 0 → M i j * M j k = M i k) :
    M.PosSemidef := by
  classical
  let r : Setoid ι :=
    { r := fun i j ↦ M i j ≠ 0
      iseqv := {
        refl := fun i ↦ by simpa only [hdiag] using (one_ne_zero : (1 : ℝ) ≠ 0)
        symm := fun {i j} h ↦ by rwa [hsymm j i]
        trans := fun {i j k} hij hjk ↦ by
          rw [← hchain i j k hij hjk]
          exact mul_ne_zero hij hjk } }
  let q := Quotient.mk r
  let a (i : ι) := (q i).out
  have ha (i : ι) : M i (a i) ≠ 0 := by
    change r.r i (a i)
    exact Quotient.exact (Quotient.out_eq (q i)).symm
  let U : Matrix ι ι ℝ := Matrix.of fun i k ↦ if a i = k then M i k else 0
  have hfact : U * Uᴴ = M := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (a i) (Finset.mem_univ _)]
    · simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial]
      by_cases h : a j = a i
      · rw [ite_eq_left h, hsymm j (a i)]
        apply hchain i (a i) j (ha i)
        rw [hsymm (a i) j, ← h]
        exact ha j
      · rw [ite_eq_right h, mul_zero]
        by_contra hij
        have hq : q i = q j := Quotient.sound (Ne.symm hij)
        exact h (congrArg Quotient.out hq.symm)
    · intro b _ hb
      simp [U, Ne.symm hb]
  rw [← hfact]
  exact Matrix.posSemidef_self_mul_conjTranspose U

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem card_delta (I J : Finset α) : (I ∆ J).card ≤ I.card + J.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)

/-- The value at a frequency representable by at most L labels, and zero elsewhere. -/
noncomputable def moment (D : Finset α → Finset β) (s : Finset α → ℝ) (L : ℕ)
    (T : Finset β) : ℝ := by
  classical
  exact if h : ∃ J, J.card ≤ L ∧ D J = T then s h.choose else 0

/-- The distance assumptions separate small representations and exclude long
representations of a difference of two tested frequencies. -/
theorem moment_posSemidef (D : Finset α → Finset β) (s : Finset α → ℝ)
    (L : ℕ) (T : ι → Finset β)
    (hD : ∀ I J, D (I ∆ J) = D I ∆ D J)
    (hs : ∀ I J, s (I ∆ J) = s I * s J) (hs0 : s ∅ = 1)
    (hfree : ∀ J, J.card ≤ 2 * L → D J = ∅ → J = ∅)
    (hsep : ∀ J, L < J.card → J.card ≤ 2 * L → ∀ i j, D J ≠ T i ∆ T j) :
    (Matrix.of fun i j ↦ moment D s L (T i ∆ T j)).PosSemidef := by
  classical
  have hvalue (I : Finset α) (hi : I.card ≤ L) : moment D s L (D I) = s I := by
    have h : ∃ J, J.card ≤ L ∧ D J = D I := ⟨I, hi, rfl⟩
    rw [moment, dite_eq_left h]
    congr 1
    apply Finset.symmDiff_eq_empty.mp
    apply hfree
    · have := h.choose_spec.1
      exact (card_delta _ _).trans (by omega)
    · rw [hD, h.choose_spec.2, Finset.symmDiff_eq_empty.mpr rfl]
  have hex (F : Finset β) (h : moment D s L F ≠ 0) :
      ∃ J, J.card ≤ L ∧ D J = F := by
    by_contra h'
    exact h (by rw [moment, dite_eq_right h'])
  apply gram_of_chain
  · intro i
    have h0 : D ∅ = ∅ := by simpa using hD ∅ ∅
    simpa [h0, hs0] using hvalue ∅ (by simp)
  · intro i j
    simp only [Matrix.of_apply, symmDiff_comm (T i) (T j)]
  · intro i j k hij hjk
    obtain ⟨I, hi, ei⟩ := hex _ hij
    obtain ⟨J, hj, ej⟩ := hex _ hjk
    have e : D (I ∆ J) = T i ∆ T k := by
      rw [hD, ei, ej, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    have h : (I ∆ J).card ≤ L := by
      by_contra! hbig
      exact hsep _ hbig ((card_delta _ _).trans (by omega)) i k e
    simp only [Matrix.of_apply]
    rw [← ei, ← ej, ← e, hvalue I hi, hvalue J hj, hvalue _ h, hs]

private theorem sign_prod (s : α → ℝ) (hs : ∀ i, s i * s i = 1) (I J : Finset α) :
    (∏ i ∈ I ∆ J, s i) = (∏ i ∈ I, s i) * ∏ i ∈ J, s i := by
  have hu : I ∆ J = (I ∪ J) \ (I ∩ J) := symmDiff_eq_sup_sdiff_inf I J
  have h : I ∩ J ⊆ I ∪ J := Finset.inter_subset_union
  rw [← Finset.prod_union_inter, ← Finset.prod_sdiff h, ← hu, mul_assoc,
    ← Finset.prod_mul_distrib]
  simp [hs]

/-- The symmetric difference of the sets with labels in J. -/
def parity (S : α → Finset β) (J : Finset α) : Finset β :=
  J.fold (· ∆ ·) ∅ S

theorem parity_add (S : α → Finset β) (I J : Finset α) :
    parity S (I ∆ J) = parity S I ∆ parity S J := by
  have hf (A B : Finset α) :
      parity S (A ∪ B) ∆ parity S (A ∩ B) = parity S A ∆ parity S B :=
    Finset.fold_union_inter
  have hu : (I ∆ J) ∪ (I ∩ J) = I ∪ J := by
    ext a
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have hi : (I ∆ J) ∩ (I ∩ J) = ∅ := by
    ext a
    simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.notMem_empty]
    tauto
  have h := hf (I ∆ J) (I ∩ J)
  have h0 : parity S ∅ = ⊥ := rfl
  rw [hu, hi, h0, symmDiff_bot] at h
  rw [← hf I J, h, symmDiff_symmDiff_cancel_right]

/-- Condition (1) in the note suffices for the full matrix on small frequencies. -/
theorem gram_of_expansion (S : α → Finset β) (s : α → ℝ)
    (k L : ℕ) (T : ι → Finset β)
    (hs : ∀ i, s i * s i = 1)
    (hexp : ∀ J, J ≠ ∅ → J.card ≤ 2 * L → 3 * (k * J.card) < 4 * (parity S J).card)
    (hsize : ∀ i, 3 * (T i).card ≤ k * L) :
    (Matrix.of fun i j ↦
      moment (parity S) (fun J ↦ ∏ a ∈ J, s a) L (T i ∆ T j)).PosSemidef := by
  apply moment_posSemidef _ _ L T (parity_add S) (sign_prod s hs) (by simp)
  · intro J hj he
    by_contra hne
    have h := hexp J hne hj
    rw [he, Finset.card_empty] at h
    omega
  · intro J hbig hj i j he
    have hne : J ≠ ∅ := by
      intro h
      rw [h, Finset.card_empty] at hbig
      omega
    have h := hexp J hne hj
    rw [he] at h
    have hle := Nat.mul_le_mul_left k hbig.le
    have hi := hsize i
    have hj' := hsize j
    have hcard := card_delta (T i) (T j)
    omega

omit [DecidableEq α] in
/-- Every nonconstant frequency of size strictly below k has its true uniform moment. -/
theorem moment_vanishes (S : α → Finset β) (s : Finset α → ℝ)
    (k L : ℕ) (T : Finset β) (hT : T ≠ ∅) (ht : T.card < k)
    (hs : ∀ a, (S a).card = k)
    (hexp : ∀ J, J ≠ ∅ → J.card ≤ 2 * L → 3 * (k * J.card) < 4 * (parity S J).card) :
    moment (parity S) s L T = 0 := by
  classical
  unfold moment
  apply dite_eq_right
  rintro ⟨J, hj, he⟩
  have hne : J ≠ ∅ := by
    intro h
    rw [h] at he
    exact hT he.symm
  by_cases h : J.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    have h1 : parity S {a} = S a := symmDiff_bot _
    rw [h1] at he
    rw [← he, hs] at ht
    exact Nat.lt_irrefl _ ht
  have hp := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
  have h2 := Nat.mul_le_mul_left k (show 2 ≤ J.card by omega)
  have h3 := hexp J hne (by omega)
  rw [he] at h3
  omega

end LocalMoments
