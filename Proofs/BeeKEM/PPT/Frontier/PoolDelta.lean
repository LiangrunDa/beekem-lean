module

public import Proofs.BeeKEM.PPT.Frontier.LearnFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool

open Live.Wide.Select.Lottery.Retry (mean mean_const mean_diff)
open Live.Wide.Select.Common.Sample (mean_add)
open Live.Phase.Learning (leave_one omitAt)
open Batch.Path (diff)

open Classical in
private noncomputable def score (p : Prop) : ℝ := if p then 1 else 0

open Classical in
private theorem omitted_le {w n : Nat} {α : Type} [Fintype α] (hw : 0 < w)
    (F : Fin w → α → Prop) (added : Fin (w^n) → Fin w → Prop)
    (extra : ∀ v x, added v x → ∃ c, F x c ∧ ¬ ∃ j : Fin n, F (finFunctionFinEquiv.symm v j) c) :
    (mean fun v ↦ mean fun x ↦ score (added v x)) ≤
      (Fintype.card α : ℝ) / ((n : ℝ) + 1) := by
  let loss (t : Fin n → Fin w) (x : Fin w) :=
    if added (finFunctionFinEquiv t) x then (1 : ℝ) else 0
  have bound (t : Fin (n+1) → Fin w) :
      (∑ i, loss (omitAt i t) (t i)) ≤ (Fintype.card α : ℝ) := by
    unfold loss
    rw [Finset.sum_boole]
    apply Nat.cast_le.mpr
    let s := Finset.univ.filter fun i ↦ added (finFunctionFinEquiv (omitAt i t)) (t i)
    have witness (i : s) : ∃ c, F (t i.val) c ∧ ¬ ∃ j, F (omitAt i.val t j) c := by
      have yes := (Finset.mem_filter.mp i.property).2
      simpa only [Equiv.symm_apply_apply] using extra _ _ yes
    choose coord mark using witness
    have inj : Function.Injective coord := by
      intro i j eq
      apply Subtype.ext
      by_contra ne
      obtain ⟨l, index⟩ := Fin.exists_succAbove_eq ne
      apply (mark j).2
      refine ⟨l, ?_⟩
      rw [omitAt, index, ← eq]
      exact (mark i).1
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective coord inj
  simpa only [loss, score, Equiv.apply_symm_apply, Nat.cast_add, Nat.cast_one] using
    leave_one hw loss (Fintype.card α) bound

open Classical in
theorem delta {w n : Nat} {α : Type} [Fintype α] (hw : 0 < w)
    (F : Bool → Fin w → α → Prop) (A : Bool → Fin w → Prop)
    (B : Fin (w^n) → Bool → Fin w → Prop)
    (sub : ∀ v b x, A b x → B v b x)
    (extra : ∀ v b x, B v b x → ¬ A b x →
      ∃ c, F b x c ∧ ¬ ∃ j : Fin n, F b (finFunctionFinEquiv.symm v j) c) :
    ENNReal.ofReal |(mean fun v ↦ diff fun b ↦ mean fun x ↦ if B v b x then (1 : ℝ) else 0) -
      (diff fun b ↦ mean fun x ↦ if A b x then (1 : ℝ) else 0)| ≤
      ENNReal.ofReal ((Fintype.card α : ℝ) / ((n : ℝ) + 1)) := by
  let base (b : Bool) := mean fun x ↦ if A b x then (1 : ℝ) else 0
  let trial v (b : Bool) := mean fun x ↦ if B v b x then (1 : ℝ) else 0
  let added (b : Bool) v x := B v b x ∧ ¬ A b x
  let loss (b : Bool) v := mean fun x ↦ score (added b v x)
  let avg (b : Bool) := mean fun v ↦ trial v b
  let bound := (Fintype.card α : ℝ) / ((n : ℝ) + 1)
  have split (b : Bool) (v : Fin (w^n)) : trial v b = base b + loss b v := by
    dsimp only [trial, base, loss, score]
    rw [← mean_add]
    apply congrArg mean
    funext x
    by_cases yes : A b x
    · simp [added, yes, sub v b x yes]
    · simp [added, yes]
  have interval (b : Bool) : base b ≤ avg b ∧ avg b ≤ base b + bound := by
    have cap : mean (loss b) ≤ bound :=
      omitted_le hw (F b) (added b) (fun v x y ↦ extra v b x y.1 y.2)
    have nn : 0 ≤ mean (loss b) := by
      unfold loss score mean
      positivity
    have eq : avg b = base b + mean (loss b) := by
      unfold avg
      simp_rw [split b]
      rw [mean_add (fun _ ↦ base b) (loss b), mean_const (Nat.pow_pos hw)]
    rw [eq]
    exact ⟨le_add_of_nonneg_right nn, add_le_add le_rfl cap⟩
  rw [mean_diff trial]
  have err : |diff avg - diff base| ≤ bound := by
    rw [diff, diff, abs_sub_le_iff]
    exact ⟨by linarith only [(interval true).2, (interval false).1],
      by linarith only [(interval false).2, (interval true).1]⟩
  exact ENNReal.ofReal_le_ofReal err

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool
