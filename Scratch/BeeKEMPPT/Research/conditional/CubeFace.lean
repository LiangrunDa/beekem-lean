import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.CubeFace

variable {ι : Type} [DecidableEq ι]

abbrev Table (ι : Type) := Finset ι → ℝ

def force (i : ι) (x : Table ι) : Table ι := fun s ↦ x (insert i s)

theorem commute (i j : ι) (x : Table ι) :
    force i (force j x) = force j (force i x) := by
  funext s
  simp only [force, Finset.insert_comm]

noncomputable section

def diff : List ι → (Table ι → ℝ) → Table ι → ℝ
  | [], f => f
  | i :: l, f => fun x ↦ diff l f x - diff l f (force i x)

theorem map_force (l : List ι) (i : ι) (f : Table ι → ℝ) (x : Table ι) :
    diff l f (force i x) = diff l (fun y ↦ f (force i y)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [diff]
    rw [commute j i x, ih, ih]

theorem face_zero (l : List ι) (i : ι) (f : Table ι → ℝ)
    (hf : ∀ x, f (force i x) = f x) (hi : i ∈ l) (x : Table ι) :
    diff l f x = 0 := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [diff]
      rw [map_force, show (fun y ↦ f (force i y)) = f from funext hf, sub_self]
    · simp only [diff, ih hi, sub_self]

theorem residual (l : List ι) (f : Table ι → ℝ)
    (h : ∀ i ∈ l, ∀ x, f (force i x) = 0) (x : Table ι) :
    diff l f x = f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have ht : ∀ j ∈ l, ∀ y, f (force j y) = 0 := fun j hj ↦ h j (List.mem_cons_of_mem i hj)
    simp only [diff, ih ht, h i (by simp), sub_zero]

theorem linear (l : List ι) (s : Finset ι) (g : ι → Table ι → ℝ) (x : Table ι) :
    diff l (fun y ↦ y ∅ - ∑ i ∈ s, g i y) x =
      diff l (fun y ↦ y ∅) x - ∑ i ∈ s, diff l (g i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [diff, ih, Finset.sum_sub_distrib]
    ring

theorem unique (l : List ι) (g : ι → Table ι → ℝ)
    (face : ∀ i ∈ l, ∀ x, g i (force i x) = g i x)
    (homit : ∀ i ∈ l, ∀ x, force i x ∅ - ∑ j ∈ l.toFinset, g j (force i x) = 0)
    (x : Table ι) :
    x ∅ - ∑ j ∈ l.toFinset, g j x = diff l (fun y ↦ y ∅) x := by
  have e := residual l (fun y ↦ y ∅ - ∑ j ∈ l.toFinset, g j y) homit x
  rw [linear, Finset.sum_eq_zero, sub_zero] at e
  · exact e.symm
  · intro i hi
    have hi' : i ∈ l := List.mem_toFinset.mp hi
    exact face_zero l i (g i) (face i hi') hi' x

end

#print axioms unique

end BeeKEM.Research.CubeFace
