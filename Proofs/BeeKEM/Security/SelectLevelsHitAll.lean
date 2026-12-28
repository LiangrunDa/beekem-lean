module

public import Proofs.BeeKEM.Security.CoveringArray

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open Finset

variable {α β : Type} [Fintype α] [Fintype β] {B n : Nat}

theorem half (s : Finset α) (large : Fintype.card α ≤ B * s.card) (pos : 0 < B) :
    2 * (Fintype.card α - s.card)^B ≤ (Fintype.card α)^B := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have sum := Nat.sub_add_cancel (card_le_univ s)
  refine le_trans ?_ ((CoveringArray.power_step (Fintype.card α - s.card) s.card l).trans
    (congrArg (· ^ (l+1)) sum).le)
  rw [two_mul]
  apply Nat.add_le_add_left
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans large)

def avoids (s : Finset α) (l : Nat) [DecidableEq α] : Finset (Fin l → α) :=
  univ.filter fun v ↦ ∀ j, v j ∉ s

theorem avoids_bound [DecidableEq α] (s : Finset α) (l : Nat) :
    (avoids s l).card ≤ (Fintype.card α - s.card)^l := by
  let f : ↥(avoids s l) → (Fin l → {x // x ∉ s}) :=
    fun v j ↦ ⟨v.val j,(mem_filter.mp v.property).2 j⟩
  have inj : Function.Injective f :=
    fun _ _ eq ↦ Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun eq j))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_subtype_compl (fun x ↦ x ∈ s),Fintype.card_coe] using
    Fintype.card_le_of_injective f inj

theorem hit_all [Nonempty α] (S : β → Finset α)
    (large : ∀ b, Fintype.card α ≤ B * (S b).card)
    (pos : 0 < B) (few : Fintype.card β < 2^n) :
    ∃ v : Fin (B*n) → α, ∀ b, ∃ j, v j ∈ S b := by
  classical
  let F := fun b ↦ avoids (S b) (B*n)
  let N := Fintype.card (Fin (B*n) → α)
  have bound (b : β) : 2^n * (F b).card ≤ N := by
    have est := Nat.pow_le_pow_left (half (S b) (large b) pos) n
    rw [mul_pow,← pow_mul,← pow_mul] at est
    simp only [N,Fintype.card_fun,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (avoids_bound (S b) (B*n))).trans est
  by_contra! none
  have all : univ.biUnion F = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨b,miss⟩ := none v
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,miss⟩⟩
  have le : 2^n * (univ.biUnion F).card ≤ Fintype.card β * N := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] using
      sum_le_sum (s := univ) (fun b _ ↦ bound b)
  rw [all,card_univ] at le
  exact (Nat.mul_lt_mul_of_pos_right few (show 0 < N from Fintype.card_pos)).not_ge le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
