module

public import Proofs.BeeKEM.Security.FlexLaw
public import Proofs.BeeKEM.Security.Programs

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex

open Averaging Batch.Path Finset MeasureTheory
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W B : Type} {n h N Q : Nat} (D : Cells P W n h N Q)
    (f : Delivery P W n h N → Fin h → B)

def row (j : Fin Q) : Row B where
  forward l := if hl : l < h then .run (f (D j true) ⟨l, hl⟩) false else .idle
  backward l := if hl : l < h then .run (f (D j false) ⟨l, hl⟩) true else .idle

def compile : Sampler B where
  challenges := Q
  layers := h
  active _ := h
  table j := if hj : j < Q then row D f ⟨j, hj⟩ else Batch.idle

def nike := compile D Delivery.nike

def se := compile D Delivery.se

theorem allows {ok : B → Prop} (legal : ∀ C i, ok (f C i)) : (compile D f).Allows ok := by
  intro j hj l _
  change j < Q at hj
  simp only [compile, dite_eq_left hj]
  apply Row.allows
  · intro r hr
    simp only [row, dite_eq_left hr, Slot.Allows]
    exact legal _ _
  · intro r hr
    simp only [row, dite_eq_left hr, Slot.Allows]
    exact legal _ _

theorem nike_allows : (nike D).Allows (fun a ↦ a.count ≤ N+1) :=
  allows D Delivery.nike (fun _ _ ↦ le_rfl)

theorem se_allows (len : P.SK → Nat) (fixed : ∀ x y, len x = len y) :
    (se D).Allows (fun a ↦ a.count ≤ N ∧ a.EqualLength len) :=
  allows D Delivery.se (fun C i ↦ ⟨le_rfl, C.legal i len (fun _ ↦ fixed _ _)⟩)

theorem row_signed (H : B → Bool → ℝ) (j : Fin Q) :
    (∑ l ∈ range (2*h), delta H (((compile D f).table j.val).slot h h l)) =
      (∑ l, diff (H (f (D j true) l))) - ∑ l, diff (H (f (D j false) l)) := by
  rw [Row.sum H _ le_rfl, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun l _ ↦ ?_
    simp only [compile, dite_eq_left j.isLt, row, dite_eq_left l.isLt]
    rfl
  · refine sum_congr rfl fun l _ ↦ ?_
    simp [compile, row, delta, prob, Hybrid.output, diff]

theorem compile_signed (H : B → Bool → ℝ) :
    2 * (Q : ℝ) * h * diff ((compile D f).prob H) =
      ∑ j, ((∑ l, diff (H (f (D j true) l))) - ∑ l, diff (H (f (D j false) l))) := by
  change 2 * (Q : ℝ) * h * (Averaging.uniform H Q h (fun _ ↦ h) (compile D f).table true -
    Averaging.uniform H Q h (fun _ ↦ h) (compile D f).table false) = _
  rw [uniform_signed, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ ↦ row_signed D f H j

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def testH := (nike D).prob (hkr (tapes S n h N))

noncomputable def testE := (se D).prob (cpa (tapes S n h N))

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
    (p : Nat → Bool → ℝ) (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (step : ∀ j b, p j.val b = (D j b).prob S 0 ∧ p (j.val+1) b = (D j b).prob S h)
    (last : diff (p Q) = 0)

include root step in
theorem signed_prefix :
    diff (p 0) - diff (p Q) =
      2 * (Q : ℝ) * h * (diff (testH D S) + diff (testE D S)) := by
  rw [← sum_range_sub' (fun k ↦ diff (p k)) Q, ← Fin.sum_univ_eq_sum_range, mul_add,
    testH, nike, testE, se, compile_signed, compile_signed, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨left, right⟩ := step j true
  obtain ⟨left', right'⟩ := step j false
  rw [diff, diff, left, right, left', right']
  linear_combination (D j true).signed S root - (D j false).signed S root

include root step last in
theorem signed :
    diff (p 0) = 2 * (Q : ℝ) * h * (diff (testH D S) + diff (testE D S)) := by
  rw [← signed_prefix D S p root step, last, sub_zero]

include root step last in
theorem bound :
    |diff (p 0)| ≤ 2 * (Q : ℝ) * h * (|diff (testH D S)| + |diff (testE D S)|) := by
  rw [signed D S p root step last, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ) * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Proofs.BeeKEM.Security.Flex
