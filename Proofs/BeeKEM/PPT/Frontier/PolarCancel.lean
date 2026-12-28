module

public import Proofs.BeeKEM.PPT.Frontier.PolarBase
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar

open Finset

noncomputable def delta (f : Finset Nat → ℝ) (s : Finset Nat) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * f t

private theorem paired {α : Type} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (f : Finset α → ℝ) :
    (∑ t ∈ (insert a s).powerset, (-1 : ℝ) ^ ((insert a s).card - t.card) * f t) =
      (∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * f (insert a t)) -
       ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * f t := by
  rw [sum_powerset_insert ha,card_insert_of_notMem ha,sub_eq_add_neg,add_comm,
    ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro t ht
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) ha),Nat.add_sub_add_right]
  intro t ht
  have le := card_le_card (mem_powerset.mp ht)
  rw [show s.card + 1 - t.card = s.card - t.card + 1 by omega,pow_succ,mul_neg_one,neg_mul]

theorem cancel {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) = 0 := by
  obtain ⟨a,ha⟩ := hs
  rw [← insert_erase ha]
  simpa only [mul_one,sub_self] using paired (notMem_erase a s) (fun _ ↦ 1)

theorem expansion (f : Finset Nat → ℝ) (s : Finset Nat) :
    ∑ u ∈ s.powerset, delta f u = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [delta]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha,← sum_add_distrib]
    refine Eq.trans ?_ (ih fun t ↦ f (insert a t))
    refine sum_congr rfl fun t ht ↦ ?_
    unfold delta
    rw [paired (notMem_mono (mem_powerset.mp ht) ha) f,add_comm,sub_add_cancel]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar
