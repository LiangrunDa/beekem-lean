import Scratch.BeeKEMPPT.Research.matrix.BalanceLoss
import Scratch.BeeKEMPPT.Research.origin_positive.WalshFiber

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset
open scoped BigOperators Classical

variable {I J R : Type} [Fintype I] [DecidableEq I]

def walsh (T : J → Finset I) (hne : ∀ j, (T j).Nonempty) (hinj : Function.Injective T) :
    Modes (I → Bool) J where
  chi j := WalshFiber.chi (T j)
  unit j w := (WalshFiber.abs_chi _ _).le
  centered j := by
    rw [Fintype.expect_eq_sum_div_card, WalshFiber.total _ (hne j), zero_div]
  ortho j k := by
    rw [Fintype.expect_eq_sum_div_card, WalshFiber.orthogonal]
    by_cases h : j = k
    · subst k
      simp
    · simp [h, hinj.ne h]

theorem walsh_loss {n : ℕ} [NeZero n] [Fintype R] {D : ℝ}
    (z : Fin n → (I → Bool) → R → ℝ)
    {A : Fin n → Type} [∀ i, Fintype (A i)]
    (T : ∀ i, A i → Finset I) (hne : ∀ i j, (T i j).Nonempty)
    (hinj : ∀ i, Function.Injective (T i))
    (b : ∀ i, R → A i → ℝ)
    (hz : ∀ i w j, z i w j = ∑ l, b i j l * WalshFiber.chi (T i l) w)
    (hD : 1 ≤ D) (size : ∀ i, (Fintype.card (A i) : ℝ) ≤ D) :
    (𝔼 x, minimum (table z x)) ≤ rate n (Fintype.card R) D :=
  loss_bound z hD (modes_control z (fun i ↦ walsh _ (hne i) (hinj i)) b hz hD size)

end Proofs.BeeKEM.Security.Balance
