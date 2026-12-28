import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

namespace Proofs.BeeKEM.Security.Balance
open Finset

variable {A : Type*}

private theorem layer_aux (L : (A → ℝ) →ₗ[ℝ] ℝ) {a c : ℝ}
    (hc : 0 ≤ c) (h0 : L (fun _ ↦ a) = 0) (S : Finset ℝ)
    {b : ℝ} (hab : a ≤ b) (hs : ∀ t ∈ S, a < t ∧ t ≤ b)
    (f : A → ℝ) (hf : ∀ x, f x ∈ insert a S)
    (hit : ∀ t, a < t → t ≤ b → L (fun x ↦ if t ≤ f x then 1 else 0) ≤ c) :
    L f ≤ (b-a)*c := by
  induction S using induction_on_max generalizing b f with
  | empty =>
    have he : f = fun _ ↦ a := by funext x; simpa using hf x
    rw [he, h0]
    exact mul_nonneg (sub_nonneg.mpr hab) hc
  | insert t S top ih =>
    obtain ⟨ht,htb⟩ := hs t (mem_insert_self _ _)
    have ll (u : ℝ) (hu : u ∈ insert a S) : u < t := by
      rcases mem_insert.mp hu with rfl | hv
      · exact ht
      · exact top u hv
    let r := (insert a S).max' (insert_nonempty _ _)
    have hr : r ∈ insert a S := max'_mem _ _
    have ar : a ≤ r := le_max' _ _ (mem_insert_self _ _)
    have rt := ll r hr
    have ht' (x : A) : f x = t ∨ f x ∈ insert a S := by
      rw [← mem_insert, insert_comm]
      exact hf x
    let g : A → ℝ := fun x ↦ min (f x) r
    have hg (x : A) : g x ∈ insert a S := by
      rcases ht' x with h | h
      · simpa only [g,h,min_eq_right rt.le] using hr
      · have hl : f x ≤ r := le_max' _ _ h
        simpa only [g,min_eq_left hl] using h
    have eq : f = g + (t-r) • (fun x ↦ if t ≤ f x then (1:ℝ) else 0) := by
      funext x
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ht' x with h | h
      · simp [g,h,min_eq_right rt.le]
      · have hl : f x ≤ r := le_max' _ _ h
        simp [g,min_eq_left hl,(ll _ h).not_ge]
    have hs' (u : ℝ) (hu : u ∈ S) : a < u ∧ u ≤ r :=
      ⟨(hs u (mem_insert_of_mem hu)).1, le_max' _ _ (mem_insert_of_mem hu)⟩
    have hit' (u : ℝ) (ha : a < u) (hu : u ≤ r) :
        L (fun x ↦ if u ≤ g x then 1 else 0) ≤ c := by
      simpa only [g, le_min_iff, hu, and_true] using hit u ha (hu.trans (rt.le.trans htb))
    rw [eq, map_add, map_smul, smul_eq_mul]
    linarith [ih ar hs' g hg hit', mul_le_mul_of_nonneg_left (hit t ht htb)
      (sub_nonneg.mpr rt.le), mul_le_mul_of_nonneg_right htb hc]

theorem layer [Fintype A] (L : (A → ℝ) →ₗ[ℝ] ℝ) {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c) (h0 : L (fun _ ↦ a) = 0) (f : A → ℝ)
    (hf : ∀ x, a ≤ f x ∧ f x ≤ b)
    (hit : ∀ t, a < t → t ≤ b → L (fun x ↦ if t ≤ f x then 1 else 0) ≤ c) :
    L f ≤ (b-a)*c := by
  refine layer_aux L hc h0 ((univ.image f).erase a) hab ?_ f ?_ hit
  · intro t ht
    obtain ⟨hne,hmem⟩ := mem_erase.mp ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp hmem
    exact ⟨lt_of_le_of_ne (hf x).1 hne.symm, (hf x).2⟩
  · intro x
    by_cases hx : f x = a
    · exact mem_insert.mpr (Or.inl hx)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hx, mem_image_of_mem _ (mem_univ x)⟩)

end Proofs.BeeKEM.Security.Balance
