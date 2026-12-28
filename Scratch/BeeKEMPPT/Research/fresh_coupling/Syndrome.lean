import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace BeeKEMResearch.Syndrome

noncomputable section
open scoped Classical
open Finset

variable {Ω G I : Type} [Fintype Ω] [Fintype I]

def spin (x : Bool) : ℝ := if x then -1 else 1

def select (x : Bool) (τ : G ≃ G) (u : G) := if x then τ u else u

def mass (u : Ω → G) (a : Ω → ℝ) (s : G) :=
  ∑ o, if u o = s then a o else 0

theorem atom (τ : G ≃ G) (ht : Function.Involutive τ) (x : Bool) (u s : G) (a : ℝ) :
    (if select x τ u = s then spin x * a else 0) -
      (if select x τ u = τ s then spin x * a else 0) =
    (if u = s then a else 0) - (if u = τ s then a else 0) := by
  have he : τ u = s ↔ u = τ s := by
    constructor
    · intro h
      rw [← h, ht u]
    · intro h
      rw [h, ht s]
  cases x
  · simp [select, spin]
  · simp only [select, spin, ite_true, τ.injective.eq_iff, he]
    split_ifs <;> ring

theorem variation (τ : G ≃ G) (ht : Function.Involutive τ)
    (x : Ω → Bool) (u : Ω → G) (a : Ω → ℝ) (s : G) :
    let D := mass (fun o ↦ select (x o) τ (u o)) (fun o ↦ spin (x o) * a o)
    D s - D (τ s) = mass u a s - mass u a (τ s) := by
  dsimp only [mass]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun o _ ↦ atom τ ht (x o) (u o) s (a o)

variable [Fintype G]

theorem mass_diff (u : Ω → G) (a b : Ω → ℝ) :
    ∑ s, |mass u a s - mass u b s| ≤ ∑ o, |a o - b o| := by
  simp only [mass, ← sum_sub_distrib]
  refine (sum_le_sum (fun s _ ↦ abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun o _ ↦ ?_
  have he (s : G) :
      |(if u o = s then a o else 0) - (if u o = s then b o else 0)| =
      (if u o = s then |a o - b o| else 0) := by
    split <;> simp
  simp [he]

theorem variation_control (τ : G ≃ G) (D R U : G → ℝ)
    (h : ∀ s, R s - R (τ s) = U s - U (τ s)) :
    (∑ s, |D s - D (τ s)|) ≤ 2 * (∑ s, |D s - R s|) + 2 * ∑ s, |U s| := by
  let cost (s : G) := |D s - R s| + |U s|
  have hi (s : G) : |D s - D (τ s)| ≤ cost s + cost (τ s) := by
    have hv := abs_sub_le (D s) (R s) (D (τ s))
    have hw := abs_sub_le (R s) (R (τ s)) (D (τ s))
    rw [h, abs_sub_comm (R (τ s))] at hw
    dsimp only [cost]
    linarith [abs_sub (U s) (U (τ s))]
  refine (sum_le_sum fun s _ ↦ hi s).trans ?_
  rw [sum_add_distrib, Equiv.sum_comp τ cost]
  unfold cost
  rw [sum_add_distrib]
  exact le_of_eq (by ring)

theorem combine (τ : G ≃ G) (ht : Function.Involutive τ)
    (S : Ω → G) (x : I → Ω → Bool) (u : I → Ω → G) (a : I → Ω → ℝ)
    (b : Ω → ℝ) (hs : ∀ i o, S o = select (x i o) τ (u i o)) :
    let q (o : Ω) := ∑ i, spin (x i o) * a i o
    (∑ s, |mass S b s - mass S b (τ s)|) ≤
        2 * (∑ o, |b o - q o|) + 2 * (∑ i, ∑ s, |mass (u i) (a i) s|) := by
  intro q
  let U (s : G) := ∑ i, mass (u i) (a i) s
  let R (s : G) := mass S q s
  have hr (s : G) : R s = ∑ i, mass S (fun o ↦ spin (x i o) * a i o) s := by
    simp only [R, mass, q]
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun o _ ↦ by by_cases h : S o = s <;> simp [h]
  have hv (s : G) : R s - R (τ s) = U s - U (τ s) := by
    rw [hr, hr]
    unfold U
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [funext (hs i)]
    exact variation τ ht (x i) (u i) (a i) s
  refine (variation_control τ (mass S b) R U hv).trans ?_
  have hu : (∑ s, |U s|) ≤ (∑ i, ∑ s, |mass (u i) (a i) s|) := by
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_le_sum fun s _ ↦ abs_sum_le_sum_abs _ _
  exact add_le_add (mul_le_mul_of_nonneg_left (mass_diff S b q) (by norm_num))
    (mul_le_mul_of_nonneg_left hu (by norm_num))

def allDiff (a : G → ℝ) := ∑ s, ∑ t, |a s - a t|

def walkDiff (τ : I → G ≃ G) (a : G → ℝ) := ∑ i, ∑ s, |a s - a (τ i s)|

private theorem split_values (τ : I → G ≃ G) (c : ℝ)
    (cut : ∀ f : G → ℝ, (∀ s, f s = 0 ∨ f s = 1) → allDiff f ≤ c * walkDiff τ f)
    (V : Finset ℝ) (a : G → ℝ) (ha : ∀ s, a s ∈ V) :
    allDiff a ≤ c * walkDiff τ a := by
  induction V using Finset.induction_on_max generalizing a with
  | empty =>
    have he (s t : G) : |a s - a t| = 0 := (notMem_empty _ (ha s)).elim
    simp [allDiff, walkDiff, he]
  | insert u V hmax ih =>
    rcases V.eq_empty_or_nonempty with rfl | hne
    · have he (s : G) : a s = u := by simpa using ha s
      simp [allDiff, walkDiff, he]
    let v := V.max' hne
    have hv : v ∈ V := max'_mem _ _
    have hvu := hmax v hv
    have hh (s : G) (hs : a s ≠ u) : a s ∈ V :=
      (mem_insert.mp (ha s)).resolve_left hs
    have hle (s : G) (hs : a s ≠ u) : a s ≤ v := le_max' _ _ (hh s hs)
    let b (s : G) := if a s = u then v else a s
    let f (s : G) : ℝ := if a s = u then 1 else 0
    have hb (s : G) : b s ∈ V := by
      by_cases hs : a s = u
      · simp [b, hs, hv]
      · simp [b, hs, hh s hs]
    have hf (s : G) : f s = 0 ∨ f s = 1 := by unfold f; split <;> simp
    have he (s t : G) :
        |a s - a t| = |b s - b t| + (u - v) * |f s - f t| := by
      by_cases hs : a s = u <;> by_cases ht : a t = u
      · simp [hs, ht, b, f]
      · have h₁ := hle t ht
        have h₂ := h₁.trans hvu.le
        simp [b, f, hs, ht, abs_of_nonneg (sub_nonneg.mpr h₁),
          abs_of_nonneg (sub_nonneg.mpr h₂)]
      · have h₁ := hle s hs
        have h₂ := h₁.trans hvu.le
        simp [b, f, hs, ht, abs_of_nonpos (sub_nonpos.mpr h₁),
          abs_of_nonpos (sub_nonpos.mpr h₂)]
      · simp [hs, ht, b, f]
    have ha' : allDiff a = allDiff b + (u - v) * allDiff f := by
      simp only [allDiff, he, sum_add_distrib, ← mul_sum]
    have ht' : walkDiff τ a = walkDiff τ b + (u - v) * walkDiff τ f := by
      simp only [walkDiff, he, sum_add_distrib, ← mul_sum]
    rw [ha', ht', mul_add, mul_left_comm c (u-v)]
    exact add_le_add (ih b hb) (mul_le_mul_of_nonneg_left (cut f hf) (sub_nonneg.mpr hvu.le))

theorem coarea (τ : I → G ≃ G) (c : ℝ)
    (cut : ∀ f : G → ℝ, (∀ s, f s = 0 ∨ f s = 1) → allDiff f ≤ c * walkDiff τ f)
    (a : G → ℝ) :
    (∑ s, |(Fintype.card G : ℝ) * a s - ∑ t, a t|) ≤ c * walkDiff τ a := by
  refine le_trans ?_ (split_values τ c cut (univ.image a) a fun s ↦ mem_image_of_mem a (mem_univ s))
  refine sum_le_sum fun s _ ↦ ?_
  simpa [sum_sub_distrib] using abs_sum_le_sum_abs (fun t : G ↦ a s - a t) univ

end
end BeeKEMResearch.Syndrome

#print axioms BeeKEMResearch.Syndrome.variation
#print axioms BeeKEMResearch.Syndrome.combine
#print axioms BeeKEMResearch.Syndrome.coarea
