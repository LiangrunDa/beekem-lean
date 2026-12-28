module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open Finset

namespace Biclique

variable {X V : Type}

theorem combine {a b n r s : Nat} (left : a^2 ≤ r) (right : b^2 ≤ n*s) :
    (a+b)^2 ≤ (n+1)*(r+s) := by
  let f : Fin 2 → Nat := ![a,b]
  let g : Fin 2 → Nat := ![1,n]
  let h : Fin 2 → Nat := ![r,s]
  have step (i : Fin 2) (_ : i ∈ univ) : (f i)^2 ≤ g i * h i := by
    fin_cases i
    · simpa [f,g,h] using left
    exact right
  have le := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ ↦ Nat.zero_le (g i)) (fun i _ ↦ Nat.zero_le (h i)) step
  simpa [Fin.sum_univ_two,f,g,h,add_comm 1 n] using le

theorem discard (A B : Finset X) :
    ∃ D : Finset X, (D = A ∨ D = B) ∧ D.card^2 ≤ (A ×ˢ B).card := by
  rw [card_product]
  rcases le_total A.card B.card with lo|lo
  · exact ⟨A,.inl rfl,by rw [sq]; exact Nat.mul_le_mul_left _ lo⟩
  exact ⟨B,.inr rfl,by rw [sq]; exact Nat.mul_le_mul_right _ lo⟩

end Biclique

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
