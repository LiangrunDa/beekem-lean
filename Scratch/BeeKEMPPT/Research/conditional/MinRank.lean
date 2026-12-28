import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Order.MinMax

namespace BeeKEM.Research.MinRank

def mark (cap : ℕ) (xs : List ℕ) : ℕ := xs.foldr min cap

theorem le_cap (cap : ℕ) (xs : List ℕ) : mark cap xs ≤ cap := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact (min_le_right x (mark cap xs)).trans ih

theorem le_member {k cap : ℕ} {xs : List ℕ} (hk : k ∈ xs) : mark cap xs ≤ k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · exact min_le_left k (mark cap xs)
    · exact (min_le_right x (mark cap xs)).trans (ih h)

theorem appears {cap : ℕ} {xs : List ℕ} (hc : mark cap xs < cap) :
    mark cap xs ∈ xs := by
  induction xs with
  | nil => exact False.elim ((lt_irrefl cap) hc)
  | cons x xs ih =>
    change min x (mark cap xs) < cap at hc
    change min x (mark cap xs) ∈ x :: xs
    rcases le_total x (mark cap xs) with h | h
    · rw [min_eq_left h]
      exact .head _
    · rw [min_eq_right h] at hc ⊢
      exact .tail _ (ih hc)

theorem lower_cap {a b : ℕ} (hab : a ≤ b) (xs : List ℕ) :
    mark a xs = min a (mark b xs) := by
  induction xs with
  | nil => exact (min_eq_left hab).symm
  | cons x xs ih =>
    change min x (mark a xs) = min a (min x (mark b xs))
    rw [ih, min_left_comm]

theorem recover {a b : ℕ} (hab : a ≤ b) (before after : List ℕ) :
    mark a (before ++ after) = min (mark a before) (mark b after) := by
  induction before with
  | nil => exact lower_cap hab after
  | cons x xs ih =>
    change min x (mark a (xs ++ after)) = min (min x (mark a xs)) (mark b after)
    rw [ih, min_assoc]

theorem reject {cap k g : ℕ} (hkg : k < g) (before after : List ℕ) :
    mark cap (before ++ k :: after) ≠ g := by
  have h := le_member (cap := cap) (xs := before ++ k :: after) (k := k) (by simp)
  exact (h.trans_lt hkg).ne

theorem witness {cap k g : ℕ} {xs : List ℕ} (hc : k < cap) (hkeep : g ≤ k)
    (hs : mark cap xs = g) (hmiss : k ∉ xs) : g ∈ xs ∧ g < k := by
  have h : g ∈ xs := by
    rw [← hs]
    apply appears
    exact hs ▸ hkeep.trans_lt hc
  exact ⟨h, hkeep.lt_of_ne (fun he ↦ hmiss (he ▸ h))⟩

#print axioms recover
#print axioms reject
#print axioms witness

end BeeKEM.Research.MinRank
