import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Finset
open scoped BigOperators

abbrev Cell (I J : Type*) := I × J × J
abbrev Draw (I J : Type*) := I → Equiv.Perm J

variable {I J : Type*} [DecidableEq J]

def B (π : Draw I J) (a : Cell I J) : ℝ := if π a.1 a.2.1 = a.2.2 then 1 else 0

theorem row [Fintype J] (π : Draw I J) (i : I) (u : J) :
    ∑ v, B π (i,u,v) = 1 := by simp [B]

variable [DecidableEq I]

def move (i : I) (v t : J) (π : Draw I J) : Draw I J :=
  fun j ↦ if j = i then (π j).trans (Equiv.swap v t) else π j

theorem twice (i : I) (v t : J) : Function.Involutive (move i v t) := by
  intro π
  funext j
  ext x
  by_cases he : j = i <;> simp [move, he]

theorem moved (i : I) (v t u : J) (π : Draw I J) :
    B (move i v t π) (i,u,v) = B π (i,u,t) := by
  have iff : Equiv.swap v t (π i u) = v ↔ π i u = t := by
    have eq := (Equiv.swap v t).injective.eq_iff (a := π i u) (b := t)
    rw [Equiv.swap_apply_right] at eq
    exact eq
  simp only [B, move, ↓reduceIte, Equiv.trans_apply, iff]

theorem fixed_column (i : I) (v t u a : J) (hv : a ≠ v) (ht : a ≠ t) (π : Draw I J) :
    B (move i v t π) (i,u,a) = B π (i,u,a) := by
  have iff : Equiv.swap v t (π i u) = a ↔ π i u = a := by
    have eq := (Equiv.swap v t).injective.eq_iff (a := π i u) (b := a)
    rw [Equiv.swap_apply_of_ne_of_ne hv ht] at eq
    exact eq
  simp only [B,move,↓reduceIte,Equiv.trans_apply,iff]

variable [Fintype I] [Fintype J]

theorem change_column (i : I) (u v t : J) (f : Draw I J → ℝ)
    (fixed : ∀ π, f (move i v t π) = f π) :
    (𝔼 π, f π * B π (i,u,v)) = 𝔼 π, f π * B π (i,u,t) := by
  symm
  refine Fintype.expect_equiv (⟨move i v t,move i v t,twice i v t,twice i v t⟩ :
    Equiv.Perm (Draw I J)) _ _ (fun π ↦ ?_)
  exact (congrArg₂ (· * ·) (fixed π) (moved i v t u π)).symm

theorem flat_column (i : I) (u v : J) (f : Draw I J → ℝ)
    (fixed : ∀ t π, f (move i v t π) = f π) :
    (𝔼 π, f π * B π (i,u,v)) = (𝔼 π, f π) / Fintype.card J := by
  have hp : 0 < (Fintype.card J : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
  rw [eq_div_iff hp.ne',mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  simp_rw [show (fun _ : J ↦ 𝔼 π, f π * B π (i,u,v)) =
    fun t ↦ 𝔼 π, f π * B π (i,u,t) from funext fun t ↦ change_column i u v t f (fixed t)]
  rw [← expect_sum_comm]
  simp only [← mul_sum,row,mul_one]

theorem mean (i : I) (u v : J) :
    (𝔼 π : Draw I J, B π (i,u,v)) = 1 / (Fintype.card J : ℝ) := by
  simpa only [one_mul,Fintype.expect_const] using
    flat_column i u v (fun _ ↦ 1) (fun _ _ ↦ rfl)

end Proofs.BeeKEM.Security.Pool
