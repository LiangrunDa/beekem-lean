import Scratch.BeeKEMPPT.Research.matrix.PoolPerm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Finset Matrix
open scoped BigOperators Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def H (x y : J) : ℝ := (if x = y then 1 else 0) - 1 / (Fintype.card J : ℝ)

def C (I J : Type*) [DecidableEq I] [DecidableEq J] [Fintype J] :
    Matrix (Cell I J) (Cell I J) ℝ :=
  Matrix.of fun a b ↦ if a.1 = b.1 then H a.2.1 b.2.1 * H a.2.2 b.2.2 else 0

def pair (a b : Cell I J) := 𝔼 π : Draw I J, B π a * B π b

theorem cross {i j : I} (hne : i ≠ j) (u v r t : J) :
    pair (i,u,v) (j,r,t) = 1 / (Fintype.card J : ℝ) / Fintype.card J := by
  rw [pair, flat_column j r t (fun π ↦ B π (i,u,v)) (fun _ _ ↦ by simp [B,move,hne]), mean]

theorem common (i : I) (u v r : J) :
    pair (i,u,v) (i,r,v) = (if u = r then 1 else 0) * (1 / (Fintype.card J : ℝ)) := by
  have point (π : Draw I J) :
      B π (i,u,v) * B π (i,r,v) = (if u = r then 1 else 0) * B π (i,u,v) := by
    by_cases hu : π i u = v
    · subst v
      simp [B, eq_comm]
    · simp [B,hu]
  simp only [pair,point,← mul_expect,mean]

theorem separate (i : I) (u v r t : J) (hne : v ≠ t) :
    ((Fintype.card J : ℝ)-1) * pair (i,u,v) (i,r,t) =
      1 / (Fintype.card J : ℝ) - pair (i,u,v) (i,r,v) := by
  have all : ∑ a, pair (i,u,v) (i,r,a) = 1 / (Fintype.card J : ℝ) := by
    simp only [pair, ← expect_sum_comm, ← mul_sum,row,mul_one,mean]
  have same (a : J) (ha : a ∈ univ.erase v) :
      pair (i,u,v) (i,r,a) = pair (i,u,v) (i,r,t) := by
    exact change_column i r a t (fun π ↦ B π (i,u,v))
      (fixed_column i a t u v (mem_erase.mp ha).1.symm hne)
  have split := sum_erase_add _ (fun a ↦ pair (i,u,v) (i,r,a)) (mem_univ v)
  rw [sum_congr rfl same, sum_const, card_erase_of_mem (mem_univ v), card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one, all] at split
  exact eq_sub_of_add_eq split

theorem second (hm : 2 ≤ Fintype.card J) (a b : Cell I J) :
    pair a b = 1 / (Fintype.card J : ℝ) / Fintype.card J +
      C I J a b / ((Fintype.card J : ℝ)-1) := by
  obtain ⟨i,u,v⟩ := a
  obtain ⟨j,r,t⟩ := b
  have h : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hm
  have hp : (0:ℝ) < Fintype.card J := by linarith
  have hp' : 0 < (Fintype.card J : ℝ)-1 := by linarith
  by_cases hi : i = j
  · subst j
    by_cases hv : v = t
    · subst t
      simp only [C, of_apply, ↓reduceIte, H, common]
      field_simp
      ring
    · have hs := separate i u v r t hv
      rw [common] at hs
      apply mul_left_cancel₀ hp'.ne'
      rw [hs]
      simp only [C, of_apply, ↓reduceIte, H, hv]
      field_simp
      ring
  · simp [C,hi,cross hi]

end Proofs.BeeKEM.Security.Pool
