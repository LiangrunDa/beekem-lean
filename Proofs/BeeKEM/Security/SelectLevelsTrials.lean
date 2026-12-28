module

public import Proofs.BeeKEM.Security.LiveAllowedTargets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset AllowedTargets

variable {X Y Z : Type} {L R : Nat}

abbrev Trials (L R h : Nat) (X : Type) := Fin L → Fin R → Bool → Fin h → X

namespace Trials

variable (u : Trials L R h X)

def compile : Averaging.Sampler X where
  challenges := L * R
  layers := h
  active _ := h
  table t := if ht : t < L * R then Batch.Path.plan (combine u ⟨t,ht⟩) 0 else Batch.idle

theorem allows {ok : X → Prop} (legal : ∀ r a b l, ok (u r a b l)) :
    (compile u).Allows ok := by
  intro t ht l _
  change t < L * R at ht
  simp only [compile, dite_eq_left ht]
  apply Averaging.Row.allows
  · intro j hj
    simp only [Batch.Path.plan, dite_eq_left hj, Averaging.Slot.Allows]
    exact legal _ _ _ _
  · intro j hj
    simp only [Batch.Path.plan, dite_eq_left hj, Averaging.Slot.Allows]
    exact legal _ _ _ _

variable (H : X → Bool → ℝ)

theorem row_signed (t : Fin (L*R)) :
    (∑ l ∈ range (2*h), Averaging.delta H (((compile u).table t.val).slot h h l)) =
      (∑ l, diff (H (combine u t true l))) - ∑ l, diff (H (combine u t false l)) := by
  rw [Averaging.Row.sum H _ le_rfl, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun l _ ↦ ?_
    simp only [compile, dite_eq_left t.isLt, Batch.Path.plan, dite_eq_left l.isLt]
    rfl
  · refine sum_congr rfl fun l _ ↦ ?_
    simp [compile, Batch.Path.plan, Averaging.delta, Averaging.prob, Hybrid.output, diff]

theorem signed :
    2 * ((L*R : Nat) : ℝ) * h * diff ((compile u).prob H) =
      ∑ r, ∑ a, diff (fun b ↦ ∑ l, diff (H (u r a b l))) := by
  change 2 * ((L*R : Nat) : ℝ) * h *
    (Averaging.uniform H (L*R) h (fun _ ↦ h) (compile u).table true -
     Averaging.uniform H (L*R) h (fun _ ↦ h) (compile u).table false) = _
  rw [Averaging.uniform_signed, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun a _ ↦ ?_
  rw [row_signed u H (finProdFinEquiv (r,a)), combine_apply]
  rfl

variable (v : Trials L R h Y) (E : Y → Bool → ℝ) (w : Trials L R h Z) (O : Z → Bool → ℝ)

theorem pair :
    (∑ r, ∑ a, diff (fun b ↦ (∑ l, diff (H (u r a b l))) + ∑ l, diff (E (v r a b l)))) =
      2 * ((L*R : Nat) : ℝ) * h * (diff ((compile u).prob H) + diff ((compile v).prob E)) := by
  rw [mul_add, signed, signed, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by unfold diff; ring

theorem triple :
    (∑ r, ∑ a, diff (fun b ↦ (∑ l, diff (H (u r a b l))) + (∑ l, diff (E (v r a b l))) +
      ∑ l, diff (O (w r a b l)))) =
      2 * ((L*R : Nat) : ℝ) * h *
        (diff ((compile u).prob H) + diff ((compile v).prob E) + diff ((compile w).prob O)) := by
  rw [mul_add, ← pair, signed, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by unfold diff; ring

end Trials

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
