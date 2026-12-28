import Scratch.BeeKEMPPT.Research.matrix.Bilateral

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
open Finset
open scoped BigOperators

def Uniform {X C : Type} [Fintype X] (g : C → X → ℝ) (n : ℕ) (e : ℝ) : Prop :=
  ∀ choose : (Fin n → X) → C,
    (𝔼 z, 𝔼 x, g (choose z) x) ≤ (𝔼 z, 𝔼 i, g (choose z) (z i)) + e

private theorem average_add {X : Type} [Fintype X] [Nonempty X]
    {f g : X → ℝ} {e : ℝ} (h : ∀ x, f x ≤ g x + e) :
    (𝔼 x, f x) ≤ (𝔼 x, g x) + e := by
  refine (expect_le_expect (s := univ) fun x _ ↦ h x).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]

private theorem rotate {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y z) = 𝔼 y, 𝔼 z, 𝔼 x, f x y z := by
  rw [expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _

variable {H U V : Type} {A : U → Type} {B : V → Type} {k K J : ℕ}
    [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    (w : Fin k → ℝ) (W : Fee H A B)
    (fit : ∀ L : Fin K → U, (Fin J → Fin k → V) → Left H A L)
    (p : (Fin K → U) → (Fin J → Fin k → V) → ∀ v, B v)

def validation :=
  𝔼 L, 𝔼 R, 𝔼 T, 𝔼 u, checkLeft w W T ((fit L R).1, fun j ↦ p L R (T j)) u

def fresh :=
  𝔼 L, 𝔼 R, 𝔼 T, checkRight w W L (fit L R) T

def trained :=
  𝔼 L, 𝔼 R, 𝔼 b, checkRight w W L (fit L R) (R b)

omit [Nonempty U] in

theorem swapLeft [NeZero K] (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (reply : ∀ L R, Replies W L (fit L R) (p L R))
    {e : ℝ} (gen : ∀ T, Uniform (checkLeft w W T) K e) :
    validation w W fit p ≤ fresh w W fit + e := by
  unfold validation fresh
  rw [rotate, rotate (fun L R T ↦ checkRight w W L (fit L R) T)]
  refine average_add fun R ↦ average_add fun T ↦ ?_
  let choose : (Fin K → U) → Right H B T :=
    fun L ↦ ((fit L R).1, fun j ↦ p L R (T j))
  refine (gen T choose).trans (add_le_add ?_ le_rfl)
  exact expect_le_expect fun L _ ↦ placed w W hw good L (fit L R) (p L R) (reply L R) T

omit [Nonempty V] in

theorem swapRight {e : ℝ} (gen : ∀ L : Fin K → U, Uniform (checkRight w W L) J e) :
    fresh w W fit ≤ trained w W fit + e := by
  unfold fresh trained
  exact average_add fun L ↦ gen L (fit L)

variable [NeZero K]

theorem swap (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (reply : ∀ L R, Replies W L (fit L R) (p L R))
    {e₁ e₂ : ℝ}
    (left : ∀ T, Uniform (checkLeft w W T) K e₁)
    (right : ∀ L : Fin K → U, Uniform (checkRight w W L) J e₂) :
    validation w W fit p ≤ trained w W fit + e₁ + e₂ := by
  exact (swapLeft w W fit p hw good reply left).trans
    ((add_le_add (swapRight w W fit right) le_rfl).trans_eq (add_right_comm _ _ _))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
