module

public import Proofs.BeeKEM.Security.VisibleRouteDiagonal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open scoped ENNReal
variable {q : Nat → Nat}

def Late (F : Nat → Nat → Nat → ℝ) :=
  ∀ a j : Nat → Nat, (∀ z, j z ≤ 2*(a z)) → (∀ d, ∃ N, ∀ z ≥ N, d ≤ a z) →
    Negligible fun z ↦ ENNReal.ofReal |F z (a z) (j z+1) - F z (a z) (j z)|

theorem square_chain (pq : PolyBound q) (F : Nat → Nat → Nat → ℝ)
    (shift : ∀ z a, F z a (2*a+1) = F z (a+1) 0)
    (low : ∀ a j : Nat → Nat, (∀ z, j z ≤ 2*(a z)+1) → (∃ d, ∀ z, a z ≤ d) →
      Negligible fun z ↦ ENNReal.ofReal |F z (a z) (j z)|)
    (high : Late F) :
    Negligible fun z ↦ ENNReal.ofReal |F z (q z+2) 0| := by
  have base := low (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) ⟨0,fun _ ↦ le_rfl⟩
  refine VisibleRoute.Prefix.combine (shells pq F shift ?_) base
  intro a j
  apply diagonal (fun z ↦ (a z).val)
  · intro d
    let r := fun z ↦ min (a z).val d
    let c := fun z ↦ min (j z).val (2*r z)
    have few : ∃ t, ∀ z, r z ≤ t := ⟨d,fun _ ↦ min_le_right _ _⟩
    have one := low r (fun z ↦ c z+1) (fun _ ↦ Nat.succ_le_succ (min_le_right _ _)) few
    have two := low r c (fun _ ↦ (min_le_right _ _).trans (Nat.le_succ _)) few
    refine (one.add two).mono fun z ↦ ?_
    split
    · rename_i le
      have col : (j z).val ≤ 2*(a z).val := Nat.le_of_lt_succ (j z).isLt
      simp only [c,r,min_eq_left le,min_eq_left col]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
    exact zero_le
  intro R grow
  let r := fun z ↦ max (a z).val (R z)
  have above (d) : ∃ N, ∀ z ≥ N, d ≤ r z := by
    obtain ⟨N,late⟩ := grow.2.2 d
    exact ⟨N,fun z ge ↦ (late z ge).trans (le_max_right _ _)⟩
  have bound (z) : (j z).val ≤ 2*r z := (Nat.le_of_lt_succ (j z).isLt).trans
    (Nat.mul_le_mul_left 2 (le_max_left _ _))
  refine (high r _ bound above).mono fun z ↦ ?_
  split
  · rename_i le
    simp only [r,max_eq_left le,le_refl]
  exact zero_le
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
