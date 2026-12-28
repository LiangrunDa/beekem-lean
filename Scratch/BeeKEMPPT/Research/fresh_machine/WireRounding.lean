module

public import Scratch.BeeKEMPPT.Research.fresh_machine.AdaptivePrice

@[expose] public section

namespace BeeKEM.GateFlow

open Finset

noncomputable section

variable {V E Ω : Type}

def signBit (b : Bool) : ℝ := if b then 1 else -1

def boolMass (b : Bool) : ℝ := if b then 1 else 0

def conflict (used : Bool) (x y : Bool) : ℝ := if used && (x != y) then 1 else 0

theorem conflict_nn (used x y : Bool) : 0 ≤ conflict used x y := by
  unfold conflict
  split <;> norm_num

theorem conflict_ones (used x y : Bool) : conflict used x y ≤ boolMass x + boolMass y := by
  cases used <;> cases x <;> cases y <;> norm_num [conflict,boolMass]

theorem conflict_zeros (used x y : Bool) : conflict used x y ≤ 2-(boolMass x + boolMass y) := by
  cases used <;> cases x <;> cases y <;> norm_num [conflict,boolMass]

variable (rank : V → ℕ) (src dst : E → V)

theorem circuit_same (g v : V → Bool) (copy used : E → Bool)
    (acyclic : ∀ e, rank (src e) < rank (dst e))
    (local_ok : ∀ x, (∀ e, dst e = x → used e = true → copy e = v (src e)) → g x = v x)
    (ok : ∀ e, used e = true → copy e = g (src e)) :
    ∀ x, g x = v x := by
  have a (k : ℕ) : ∀ x, rank x < k → g x = v x := by
    induction k with
    | zero => intro x h; omega
    | succ k ih =>
      intro x hx
      apply local_ok
      intro e he u
      have lt := acyclic e
      rw [he] at lt
      exact (ok e u).trans (ih _ (by omega))
  exact fun x ↦ a (rank x+1) x (Nat.lt_succ_self _)

variable [Fintype E] [Fintype Ω]

theorem conflict_controls (g v : V → Bool) (copy used : E → Bool) (y : V)
    (acyclic : ∀ e, rank (src e) < rank (dst e))
    (local_ok : ∀ x, (∀ e, dst e = x → used e = true → copy e = v (src e)) → g x = v x) :
    |signBit (g y) - signBit (v y)| ≤
      2 * ∑ e, conflict (used e) (copy e) (g (src e)) := by
  by_cases h : ∀ e, used e = true → copy e = g (src e)
  · rw [circuit_same rank src dst g v copy used acyclic local_ok h y,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ conflict_nn _ _ _)
  · obtain ⟨e,h⟩ := not_forall.mp h
    obtain ⟨u,d⟩ := not_imp.mp h
    have t := single_le_sum (f := fun j ↦ conflict (used j) (copy j) (g (src j)))
      (fun _ _ ↦ conflict_nn _ _ _) (mem_univ e)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2))
    cases g y <;> cases v y <;> norm_num [signBit,conflict,u,d]

def collision (μ : Ω → ℝ) (used x y : Ω → Bool) : ℝ :=
  ∑ w, μ w * conflict (used w) (x w) (y w)

theorem collision_bound (μ : Ω → ℝ) (used x y : Ω → Bool)
    (nn : ∀ w, 0 ≤ μ w) (total : ∑ w, μ w = 1) {p : ℝ}
    (hx : ∑ w, μ w * boolMass (x w) = p) (hy : ∑ w, μ w * boolMass (y w) = p) :
    collision μ used x y ≤ 2 * min p (1-p) := by
  have a := sum_le_sum (s := univ) fun w _ ↦
    mul_le_mul_of_nonneg_left (conflict_ones (used w) (x w) (y w)) (nn w)
  have b := sum_le_sum (s := univ) fun w _ ↦
    mul_le_mul_of_nonneg_left (conflict_zeros (used w) (x w) (y w)) (nn w)
  simp only [mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul,total,hx,hy] at a b
  unfold collision
  rcases le_total p (1-p) with e|e
  · rw [min_eq_left e]; linarith
  · rw [min_eq_right e]; linarith

theorem circuit_error (μ : Ω → ℝ) (g v : Ω → V → Bool) (copy used : Ω → E → Bool)
    (y : V) (nn : ∀ w, 0 ≤ μ w) (acyclic : ∀ e, rank (src e) < rank (dst e))
    (local_ok : ∀ w x, (∀ e, dst e = x → used w e = true → copy w e = v w (src e)) →
      g w x = v w x) :
    |(∑ w, μ w * signBit (g w y)) - ∑ w, μ w * signBit (v w y)| ≤
      2 * ∑ e, collision μ (fun w ↦ used w e) (fun w ↦ copy w e) (fun w ↦ g w (src e)) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold collision
  rw [sum_comm (s := (univ : Finset E)),mul_sum]
  refine sum_le_sum ?_
  intro w _
  rw [← mul_sub,abs_mul,abs_of_nonneg (nn w),← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (conflict_controls rank src dst _ _ _ _ y acyclic (local_ok w)) (nn w)

theorem certified_error (μ : Ω → ℝ) (g v : Ω → V → Bool) (copy used : Ω → E → Bool)
    (live : Ω → V → Bool) (y : V) (nn : ∀ w, 0 ≤ μ w)
    (acyclic : ∀ e, rank (src e) < rank (dst e))
    (target : ∀ w, live w y = true)
    (past : ∀ w e, used w e = true → live w (src e) = true)
    (local_ok : ∀ w x, live w x = true →
      (∀ e, dst e = x → used w e = true → copy w e = v w (src e)) → g w x = v w x) :
    |(∑ w, μ w * signBit (g w y)) - ∑ w, μ w * signBit (v w y)| ≤
      2 * ∑ e, collision μ (fun w ↦ used w e) (fun w ↦ copy w e) (fun w ↦ g w (src e)) := by
  let G : Ω → V → Bool := fun w x ↦ if live w x then g w x else v w x
  have help (w : Ω) (x : V)
      (h : ∀ e, dst e = x → used w e = true → copy w e = v w (src e)) :
      G w x = v w x := by
    unfold G
    split
    · next t => exact local_ok w x t h
    · rfl
  have q := circuit_error rank src dst μ G v copy used y nn acyclic help
  have gy (w : Ω) : G w y = g w y := by simp [G,target]
  have rel (w : Ω) (e : E) :
      conflict (used w e) (copy w e) (G w (src e)) =
        conflict (used w e) (copy w e) (g w (src e)) := by
    cases h : used w e with
    | true => simp [G,past w e h]
    | false => simp [conflict]
  unfold collision at q ⊢
  simpa only [gy,rel] using q

end
end BeeKEM.GateFlow
