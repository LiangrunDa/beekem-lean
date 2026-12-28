import Scratch.BeeKEMPPT.Research.matrix.BilateralValidation

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
open Finset
open scoped BigOperators

private theorem coordinate {X : Type} [Fintype X] [Nonempty X] {n : ℕ}
    (f : X → ℝ) (i : Fin n) : (𝔼 z : Fin n → X, f (z i)) = 𝔼 x, f x := by
  refine (Fintype.expect_equiv (Equiv.funSplitAt i X) _ (fun x ↦ f x.1) (fun _ ↦ rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

private theorem iid {X : Type} [Fintype X] [Nonempty X] (n : ℕ) [NeZero n]
    (f : X → ℝ) : (𝔼 z : Fin n → X, 𝔼 i, f (z i)) = 𝔼 x, f x :=
  Joint.unbiased n f

variable {H U V : Type} {A : U → Type} {B : V → Type} {k K J : ℕ}
    [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    (w : Fin k → ℝ) (W : Fee H A B)

abbrev Rule (H : Type) (A : U → Type) (B : V → Type) :=
  H × (∀ u, A u) × (∀ v, B v)

def average (t : Rule H A B) := 𝔼 u, 𝔼 v, W t.1 u (t.2.1 u) v (t.2.2 v)

def population := sInf (Set.range (average W))

def base (t : Rule H A B) (L : Fin K → U) : Left H A L :=
  (t.1, fun i ↦ t.2.1 (L i))

def candidate (t : Rule H A B) (L : Fin K → U) (R : Fin J → Fin k → V) :=
  cost w W L (base t L) R (fun b j ↦ t.2.2 (R b j))

omit [Fintype U] [Nonempty U] in
private theorem row_mean (t : Rule H A B) (L : Fin K → U) :
    (𝔼 T, cross w W L (base t L) T (fun j ↦ t.2.2 (T j))) =
      (∑ j, w j) * (𝔼 i, 𝔼 v, W t.1 (L i) (t.2.1 (L i)) v (t.2.2 v)) := by
  unfold cross
  rw [expect_sum_comm, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_expect]
  refine congrArg (w j * ·) ?_
  rw [coordinate (fun v ↦ column W L (base t L) v (t.2.2 v)) j]
  exact expect_comm _ _ _

theorem candidate_mean (K J : ℕ) [NeZero K] [NeZero J] (t : Rule H A B) :
    (𝔼 L : Fin K → U, 𝔼 R : Fin J → Fin k → V, candidate w W t L R) =
      (∑ j, w j) * average W t := by
  have h (L : Fin K → U) :
      (𝔼 R : Fin J → Fin k → V, candidate w W t L R) =
        (∑ j, w j) * (𝔼 i, 𝔼 v, W t.1 (L i) (t.2.1 (L i)) v (t.2.2 v)) := by
    unfold candidate cost
    exact (iid J (fun T ↦ cross w W L (base t L) T (fun j ↦ t.2.2 (T j)))).trans
      (row_mean w W t L)
  simp_rw [h]
  rw [← mul_expect]
  exact congrArg ((∑ j, w j) * ·) (iid K (fun u ↦ 𝔼 v, W t.1 u (t.2.1 u) v (t.2.2 v)))

variable [NeZero K] [NeZero J]
    (fit : ∀ L : Fin K → U, (Fin J → Fin k → V) → Left H A L)
    (p : (Fin K → U) → (Fin J → Fin k → V) → ∀ v, B v)

theorem comparison (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (best : ∀ L R, Optimal w W L R (fit L R)) (t : Rule H A B) :
    trained w W fit ≤ min 2 ((∑ j, w j) * average W t) := by
  unfold trained
  refine le_min (expect_le univ_nonempty fun _ _ ↦ expect_le univ_nonempty fun _ _ ↦
    expect_le univ_nonempty fun _ _ ↦ min_le_left _ _) ?_
  rw [← candidate_mean w W K J t]
  exact expect_le_expect fun L _ ↦ expect_le_expect fun R _ ↦
    (training w W hw good L R (fit L R) (best L R) (base t L)
      (fun b j ↦ t.2.2 (R b j))).trans (min_le_right _ _)

theorem optimal_bound [Nonempty (Rule H A B)] (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (best : ∀ L R, Optimal w W L R (fit L R)) :
    trained w W fit ≤ min 2 ((∑ j, w j) * population W) := by
  obtain ⟨t⟩ := (inferInstance : Nonempty (Rule H A B))
  have fixed := comparison w W fit hw good best t
  refine le_min (fixed.trans (min_le_left _ _)) ?_
  rcases (sum_nonneg (s := univ) fun j _ ↦ hw j).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    simpa only [← hz, zero_mul] using fixed.trans (min_le_right _ _)
  rw [← div_le_iff₀' hp]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨t',rfl⟩
  exact (div_le_iff₀' hp).mpr ((comparison w W fit hw good best t').trans (min_le_right _ _))

theorem validation_bound [Nonempty (Rule H A B)] (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (best : ∀ L R, Optimal w W L R (fit L R))
    (reply : ∀ L R, Replies W L (fit L R) (p L R))
    {e₁ e₂ : ℝ}
    (left : ∀ T, Uniform (checkLeft w W T) K e₁)
    (right : ∀ L : Fin K → U, Uniform (checkRight w W L) J e₂) :
    validation w W fit p ≤ min 2 ((∑ j, w j) * population W) + e₁ + e₂ :=
  (swap w W fit p hw good reply left right).trans
    (add_le_add (add_le_add (optimal_bound w W fit hw good best) le_rfl) le_rfl)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
