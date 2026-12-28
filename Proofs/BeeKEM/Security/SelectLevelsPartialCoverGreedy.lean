module

public import Proofs.BeeKEM.Security.SelectLevelsPartialCoverShare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover

open Finset

variable {α β : Type} [DecidableEq α] {s a n p B L d : Nat}
    {D T : Finset α} {H : β → Finset α}

theorem remove_bound (many : D.card ≤ p*(D ∩ T).card) :
    p * (D \ T).card ≤ (p-1) * D.card := by
  have sum := card_sdiff_add_card_inter D T
  have scaled := congrArg (p * ·) sum
  rw [Nat.mul_add] at scaled
  rw [Nat.sub_mul,one_mul]
  omega

theorem power_half (pos : 0 < p) (d : Nat) : 2^d * (p-1)^(p*d) ≤ p^(p*d) := by
  let s : Finset (Fin p) := {⟨0,pos⟩}
  have le : 2 * (p-1)^p ≤ p^p := by
    have ok : Fintype.card (Fin p) ≤ p*s.card := by simp [s]
    simpa only [s,Fintype.card_fin,card_singleton] using Biased.half s ok pos
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left le d

def Progress (H : β → Finset α) (D : Finset α) (p n : Nat) :=
  ∀ Q ⊆ D, n ≤ Q.card → ∃ c, Q.card ≤ p*(Q ∩ H c).card

variable [DecidableEq β]

theorem shrink (step : Progress H D p n) (j : Nat) :
    ∃ C : Finset β, C.card ≤ j ∧
      let Q := D \ C.biUnion H
      Q.card < n ∨ p^j * Q.card ≤ (p-1)^j * D.card := by
  induction j with
  | zero => exact ⟨∅,le_rfl,Or.inr (by simp)⟩
  | succ j ih =>
    obtain ⟨C,size,sub⟩ := ih
    let Q := D \ C.biUnion H
    by_cases few : Q.card < n
    · exact ⟨C,Nat.le_succ_of_le size,.inl few⟩
    obtain ⟨c,many⟩ := step Q sdiff_subset (not_lt.mp few)
    have small := remove_bound many
    have old := sub.resolve_left few
    refine ⟨insert c C,(card_insert_le c C).trans (Nat.succ_le_succ size),Or.inr ?_⟩
    have eq : D \ (insert c C).biUnion H = Q \ H c := by
      ext x
      simp only [Q,mem_sdiff,biUnion_insert,mem_union]
      tauto
    rw [eq,pow_succ p,pow_succ' (p-1)]
    calc
      _ = p^j * (p * (Q \ H c).card) := by rw [mul_assoc]
      _ ≤ p^j * ((p-1)*Q.card) := Nat.mul_le_mul_left _ small
      _ = (p-1) * (p^j*Q.card) := by ac_rfl
      _ ≤ (p-1) * ((p-1)^j*D.card) := Nat.mul_le_mul_left _ old
      _ = _ := by rw [mul_assoc]

theorem near_cover (pos : 0 < p) (many : 0 < n) (step : Progress H D p n) (few : D.card < 2^d) :
    ∃ C : Finset β, C.card ≤ p*d ∧ (D \ C.biUnion H).card < n := by
  obtain ⟨C,size,rest⟩ := shrink step (p*d)
  refine ⟨C,size,?_⟩
  by_contra small
  have bound := rest.resolve_left small
  have one : 1 ≤ (D \ C.biUnion H).card := by omega
  have le := Nat.mul_le_mul_left (2^d) ((Nat.le_mul_of_pos_right _ one).trans bound)
  rw [← mul_assoc] at le
  exact (Nat.mul_lt_mul_of_pos_left few (Nat.pow_pos pos)).not_ge
    (by rw [mul_comm _ (2^d)]; exact le.trans (Nat.mul_le_mul_right _ (power_half pos d)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover
