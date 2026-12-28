module

public import Proofs.BeeKEM.Security.SelectLevelsSeparatorCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {T A B D : Row m} {p r : Order m} {a b L : Nat}

abbrev Instance (m : Nat) := Row m × Row m

def tasks (m L : Nat) : Finset (Instance m) :=
  univ.filter fun x ↦ x.2 ⊆ x.1 ∧ x.1.card.choose x.2.card ≤ L

def accepts (p : Order m) : Finset (Instance m) :=
  univ.filter fun x ↦ p ∈ orders x.1 x.2

theorem sum_hits (Q : Finset (Instance m)) :
    ∑ p : Order m, (Q ∩ accepts p).card = ∑ x ∈ Q, (orders x.1 x.2).card := by
  calc
    _ = ∑ p : Order m, ∑ x ∈ Q, if p ∈ orders x.1 x.2 then 1 else 0 := by
      refine sum_congr rfl fun p _ ↦ ?_
      rw [sum_boole,Nat.cast_id]
      congr 1
      ext x
      simp [accepts]
    _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]

theorem progress (m L : Nat) : PartialCover.Progress accepts (tasks m L) L 1 := by
  intro Q sub _
  have total : ∑ _x ∈ Q, Fintype.card (Order m) ≤ L * ∑ p : Order m, (Q ∩ accepts p).card := by
    rw [sum_hits,mul_sum]
    refine sum_le_sum fun x mem ↦ ?_
    obtain ⟨inc,le⟩ := (mem_filter.mp (sub mem)).2
    exact (count inc).symm.le.trans (Nat.mul_le_mul_right _ le)
  by_contra! small
  rw [mul_sum] at total
  have strict : ∑ p : Order m, L * (Q ∩ accepts p).card < ∑ _p : Order m, Q.card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun p _ ↦ small p)
  simp only [sum_const,smul_eq_mul,card_univ] at strict total
  exact strict.not_ge (by rw [mul_comm (Fintype.card (Order m))]; exact total)

def length (m : Nat) := m+1+(m+1)+1

theorem small (m L : Nat) : (tasks m L).card < 2^length m := by
  refine (card_le_univ _).trans_lt ?_
  change Fintype.card (Finset (Fin (m+1)) × Finset (Fin (m+1))) < _
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← pow_add]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

theorem selected (m : Nat) (pos : 0 < L) :
    PartialCover.Cost accepts (tasks m L) (L * length m) := by
  obtain ⟨C,num,rest⟩ := PartialCover.near_cover pos Nat.one_pos (progress m L) (small m L)
  exact ⟨C,num,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ rest)))⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator
