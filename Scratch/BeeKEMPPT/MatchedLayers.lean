import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.MatchedLayers
open Finset
open scoped BigOperators

variable {I E : Type}

abbrev Triple (I E : Type) := (I → E) × (I → E) × (I → E)

def sel (m : I → Bool) (a b : I → E) : I → E :=
  fun i => if m i then a i else b i

def orient (x : I → Bool) (t : Triple I E) : Triple I E :=
  (sel x t.2.1 t.1, sel x t.1 t.2.1, t.2.2)

theorem orient_twice (x : I → Bool) (t : Triple I E) :
    orient x (orient x t) = t := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> funext i <;>
    cases h : x i <;> simp [orient, sel, h]

def restore (x : I → Bool) (f : (I → E) → I → Bool) (t : Triple I E) :
    Triple I E :=
  let swapAt := fun i => !x i && f t.1 i
  (t.1, sel swapAt t.2.2 t.2.1, sel swapAt t.2.1 t.2.2)

theorem restore_twice (x : I → Bool) (f : (I → E) → I → Bool) (t : Triple I E) :
    restore x f (restore x f t) = t := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i <;>
    cases h : x i <;> cases h' : f t.1 i <;> simp [restore, sel, h, h']

def test (x : I → Bool) (f : (I → E) → I → Bool)
    (g : (I → E) → (I → E) → ℝ) (t : Triple I E) : ℝ :=
  let v := sel x t.2.1 t.1
  g v (sel (f v) t.2.1 t.2.2)

def aligned (x : I → Bool) (f : (I → E) → I → Bool)
    (g : (I → E) → (I → E) → ℝ) (t : Triple I E) : ℝ :=
  g t.1 (sel (fun i => x i && f t.1 i) t.1 t.2.2)

theorem transport (x : I → Bool) (f : (I → E) → I → Bool)
    (g : (I → E) → (I → E) → ℝ) (t : Triple I E) :
    test x f g (orient x t) = aligned x f g (restore x f t) := by
  have hv : sel x (orient x t).2.1 (orient x t).1 = t.1 :=
    congrArg Prod.fst (orient_twice x t)
  dsimp only [test]
  rw [hv]
  apply congrArg (g t.1)
  funext i
  cases h : x i <;> cases h' : f t.1 i <;> simp [sel, orient, restore, h, h']

def perm (x : I → Bool) : Equiv.Perm (Triple I E) :=
  ⟨orient x, orient x, orient_twice x, orient_twice x⟩

def dependent (x : I → Bool) (f : (I → E) → I → Bool) : Equiv.Perm (Triple I E) :=
  ⟨restore x f, restore x f, restore_twice x f, restore_twice x f⟩

theorem law [Fintype I] [DecidableEq I] [Fintype E] (x : I → Bool)
    (f : (I → E) → I → Bool) (g : (I → E) → (I → E) → ℝ) :
    (𝔼 t, test x f g t) = 𝔼 t, aligned x f g t := by
  calc
    _ = 𝔼 t, test x f g (orient x t) :=
      (Fintype.expect_equiv (perm x) _ (test x f g) (fun _ => rfl)).symm
    _ = 𝔼 t, aligned x f g (restore x f t) := by simp_rw [transport]
    _ = _ := Fintype.expect_equiv (dependent x f) _ _ (fun _ => rfl)

theorem adaptive [Fintype I] [DecidableEq I] [Fintype E] {L : Type}
    (x : I → Bool) (choose : (I → E) → I → L)
    (w : L → I → Bool) (g : (I → E) → (I → E) → ℝ) :
    (𝔼 t, test x (fun v i => w (choose v i) i) g t) =
      𝔼 t, test (fun _ => true) (fun v i => x i && w (choose v i) i) g t := by
  rw [law, law]
  simp only [aligned, Bool.true_and]

variable {L : Type} [Fintype L] [DecidableEq L]

def sign (s : L → Bool) : ℝ := ∏ j, if s j then (1 : ℝ) else -1

def mono (A : Finset L) (s : L → Bool) : ℝ :=
  ∏ j, if j ∈ A then (if s j then (1 : ℝ) else 0) else 1

theorem keep (A : Finset L) :
    ∑ s : L → Bool, sign s * mono A s = (if A = univ then 1 else 0) := by
  simp only [sign, mono, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : L => Bool)
    (fun j t => (if t then (1 : ℝ) else -1) *
                  (if j ∈ A then if t then (1 : ℝ) else 0 else 1))]
  by_cases h : A = univ
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp (mt eq_univ_of_forall h)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem select {U : Type} [Fintype U] (d : U → ℝ) (layers : U → Finset L) :
    ∑ s : L → Bool, sign s * ∑ u, d u * mono (layers u) s =
      ∑ u, if layers u = univ then d u else 0 := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [mul_left_comm (sign _) (d u)]
  rw [← Finset.mul_sum, keep]
  split <;> simp

def mass : ℕ → ℕ
  | 0 => 1
  | j+1 => 2*mass j + 3^j

theorem count (j : ℕ) : mass j = 3^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mass, ih, pow_succ]; ring

end Proofs.BeeKEM.Security.MatchedLayers
