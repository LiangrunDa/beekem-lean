module

public import Scratch.BeeKEMPPT.Research.fresh_machine.AnchorEntropy

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {K L A : Type} [Fintype K] [Fintype L]

def SameMarginal (p r : K → ℝ) (g : K → A) : Prop :=
  ∀ f : A → ℝ, meanOf p (f ∘ g) = meanOf r (f ∘ g)

theorem divergence_same (r : K → ℝ) : divergence r r = 0 := by
  simp [divergence,xlog]

theorem zero_divergence {p q : K → ℝ} (hp : Dist p) (hq : Dist q)
    (cover : ∀ k, q k = 0 → p k = 0) (h : divergence p q ≤ 0) : p = q := by
  classical
  funext j
  let f (k : K) : ℝ := if j = k then 1 else 0
  have z (x : K → ℝ) : meanOf x f = x j := by simp [meanOf,f]
  have hf (k : K) : |f k| ≤ 1 := by unfold f; split <;> norm_num
  have v := gap_cost hp hq cover hf
    (show 0 ≤ |p j-q j|/2 by positivity)
  rw [z,z] at v
  exact eq_of_abs_sub_nonpos (by nlinarith [sq_nonneg |p j-q j|])

theorem local_support {p r : K → ℝ} (hp : Dist p)
    (g : L → K → A) (u : L → A → ℝ)
    (h : ∀ k, r k = ∏ l, u l (g l k))
    (eq : ∀ l, SameMarginal p r (g l)) :
    ∀ k, r k = 0 → p k = 0 := by
  intro k hk
  rw [h] at hk
  obtain ⟨l,hl,z⟩ := prod_eq_zero_iff.mp hk
  let f (a : A) : ℝ := if u l a = 0 then 1 else 0
  have a : meanOf r (f ∘ g l) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases e : u l (g l j) = 0
    · exact mul_eq_zero_of_left ((h j).trans (prod_eq_zero_iff.mpr ⟨l,hl,e⟩)) _
    · simp [f,e]
  have b := (eq l f).trans a
  have c (j : K) (_ : j ∈ univ) : 0 ≤ p j * (f ∘ g l) j := by
    apply mul_nonneg (hp.1 j)
    simp only [Function.comp_apply,f]
    split <;> norm_num
  have d := (sum_eq_zero_iff_of_nonneg c).mp b k (mem_univ _)
  simpa [f,z] using d

theorem local_divergence {p r : K → ℝ} (hp : Dist p)
    (g : L → K → A) (u : L → A → ℝ)
    (h : ∀ k, r k = ∏ l, u l (g l k))
    (eq : ∀ l, SameMarginal p r (g l)) :
    divergence p r = lawEntropy r - lawEntropy p := by
  let φ := fun l ↦ (fun a ↦ log (u l a)) ∘ g l
  have e (k : K) (hk : r k ≠ 0) : log (r k) = ∑ l, φ l k := by
    rw [h] at hk ⊢
    exact log_prod (prod_ne_zero_iff.mp hk)
  have a := local_support hp g u h eq
  rw [compare_anchor p r r,divergence_same,factors φ e (fun _ z ↦ z) a]
  have b (l : L) : meanOf p (φ l) = meanOf r (φ l) := eq l _
  simp [b]

theorem local_unique {p r : K → ℝ} (hp : Dist p) (hr : Dist r)
    (g : L → K → A) (u : L → A → ℝ)
    (h : ∀ k, r k = ∏ l, u l (g l k))
    (eq : ∀ l, SameMarginal p r (g l)) (small : lawEntropy r ≤ lawEntropy p) : p = r := by
  apply zero_divergence hp hr (local_support hp g u h eq)
  rw [local_divergence hp g u h eq]
  exact sub_nonpos.mpr small

theorem minimum_join {I : Type} [Nonempty I] [Fintype I]
    (P : I → K → ℝ) (g : I → L → K → A) (u : I → L → A → ℝ)
    (hp : ∀ i, Dist (P i)) (h : ∀ i k, P i k = ∏ l, u i l (g i l k)) :
    ∃ j, ∀ i, (∀ l, SameMarginal (P i) (P j) (g j l)) → P i = P j := by
  obtain ⟨j,_,small⟩ := exists_min_image univ (fun i ↦ lawEntropy (P i)) univ_nonempty
  exact ⟨j,fun i eq ↦ local_unique (hp i) (hp j) (g j) (u j) (h j) eq (small i (mem_univ _))⟩

end
end BeeKEM.GateFlow
