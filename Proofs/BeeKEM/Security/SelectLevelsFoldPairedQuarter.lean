module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedUniform

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

noncomputable def passed (R : (Fin s → Fin n → I) → Prop) : Finset (Fin s → Fin n → I) := by
  classical
  exact univ.filter R

variable {R : (Fin s → Fin n → I) → Prop} {t : Fin s → Fin n → I}

theorem mem_passed : t ∈ passed R ↔ R t := by
  classical
  simp only [passed,mem_filter,mem_univ,true_and]

def Most (R : (Fin s → Fin n → I) → Prop) :=
  3*Fintype.card (Fin s → Fin n → I) ≤ 4*(passed R).card

def Some (R : (Fin s → Fin n → I) → Prop) :=
  Fintype.card (Fin s → Fin n → I) < 4*(passed R).card

theorem Most.some (high : Most R) (pos : 0 < Fintype.card I) : Some R := by
  have h : 0 < Fintype.card (Fin s → Fin n → I) := by
    rw [Fintype.card_fun,Fintype.card_fun]
    exact pow_pos (pow_pos pos _) _
  unfold Most at high
  unfold Some
  omega

variable [Fintype V] {P : V → Bool → I → Bool}

theorem quarter {b t : Nat} (ok : 2^s*b ≤ Fintype.card V*t)
    (wide : 4*Fintype.card V ≤ 2^s) : 4*b ≤ t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ ok).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ wide)

theorem sufficient (pos : 0 < Fintype.card I)
    (hn : 0 < n) (large : 16*a^2 ≤ n) (wide : 4*Fintype.card V ≤ 2^s)
    (low : ∀ v, a*distance (P v) ≤ Fintype.card I)
    (keep : ∀ t, (∀ v, checks (P v) a t) → R t) : Most R := by
  classical
  obtain ⟨B,rate,ok⟩ := uniform P pos hn large s
  have le := quarter rate wide
  have sub : (passed R)ᶜ ⊆ B := by
    intro t h
    by_contra out
    exact mem_compl.mp h (mem_passed.mpr (keep t (fun v ↦ (ok t out v).1 (low v))))
  have sm := card_le_card sub
  rw [card_compl] at sm
  unfold Most
  omega

theorem extract (pos : 0 < Fintype.card I)
    (hn : 0 < n) (large : 16*a^2 ≤ n) (wide : 4*Fintype.card V ≤ 2^s)
    (high : Some R) (keep : ∀ t, R t → ∃ v, checks (P v) a t) :
    ∃ v, a*distance (P v) ≤ 3*Fintype.card I := by
  obtain ⟨B,rate,ok⟩ := uniform P pos hn large s
  have sub : ¬passed R ⊆ B := fun inc ↦ high.not_ge
    ((Nat.mul_le_mul_left _ (card_le_card inc)).trans (quarter rate wide))
  obtain ⟨t,m,out⟩ := not_subset.mp sub
  obtain ⟨v,h⟩ := keep t (mem_passed.mp m)
  exact ⟨v,(ok t out v).2 h⟩

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
