module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsSample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Separator (Order orders fee)

variable {A B : Separator.Row m} {x y : User m} {p : Order m}

theorem lower (free : Disjoint A B) :
    Fintype.card (Sample m) ≤ 6 * fee A B ^ 2 * (hits A B).card := by
  by_cases edge : A = ∅ ∨ B = ∅
  · have pos := fee_pos A B
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul (show 3 ≤ 6 * fee A B ^ 2 from
      (show 3 ≤ 6 by decide).trans (Nat.le_mul_of_pos_right _ (pow_pos pos 2))) (empty_side edge)
  obtain ⟨left,right⟩ := not_or.mp edge
  have l := ne_empty_iff_nonempty.mp left
  have r := ne_empty_iff_nonempty.mp right
  have le : A.card + B.card + 1 ≤ 2 * fee A B := by
    have a := left_le (A := A) r
    have b := right_le (B := B) l
    omega
  rw [← mixed_count free l r]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ le)).trans ?_)
  exact le_of_eq (by ring)

theorem upper (free : Disjoint A B) :
    fee A B * (hits A B).card ≤ Fintype.card (Sample m) := by
  by_cases edge : A = ∅ ∨ B = ∅
  · have eq : fee A B = 1 := by rcases edge with rfl|rfl <;> simp [fee]
    rw [eq,one_mul]
    exact card_le_univ _
  obtain ⟨left,right⟩ := not_or.mp edge
  rw [← mixed_count free (ne_empty_iff_nonempty.mp left) (ne_empty_iff_nonempty.mp right)]
  exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

abbrev Stack (q h : Nat) := Fin h → Sample q
abbrev Layers (q h : Nat) := Fin h → Separator.Row q

def price (L U : Layers q h) := ∏ d, fee (L d) (U d)
def satisfying (L U : Layers q h) := Fintype.piFinset fun d ↦ hits (L d) (U d)

variable {L U : Layers q h} {v : Stack q h}

theorem mem_satisfying : v ∈ satisfying L U ↔
    ∀ d, L d ⊆ pick (v d) ∧ Disjoint (pick (v d)) (U d) := by
  simp only [satisfying,Fintype.mem_piFinset,mem_hits]

theorem price_pos (L U : Layers q h) : 0 < price L U :=
  prod_pos fun _ _ ↦ fee_pos ..

theorem stack_lower (free : ∀ d, Disjoint (L d) (U d)) :
    Fintype.card (Stack q h) ≤ 6^h * price L U ^ 2 * (satisfying L U).card := by
  have step := prod_le_prod (s := univ) fun d _ ↦ lower (free d)
  rw [satisfying,Fintype.card_piFinset,Fintype.card_fun,price]
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow] using step

theorem stack_upper (free : ∀ d, Disjoint (L d) (U d)) :
    price L U * (satisfying L U).card ≤ Fintype.card (Stack q h) := by
  have step := prod_le_prod (s := univ) fun d _ ↦ upper (free d)
  rw [satisfying,Fintype.card_piFinset,Fintype.card_fun,price]
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using step

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
