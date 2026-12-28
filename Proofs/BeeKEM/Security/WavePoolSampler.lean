module

public import Proofs.BeeKEM.Security.WavePoolOutput
public import Proofs.BeeKEM.Security.Composition
public import Proofs.BeeKEM.Security.MarkedSum

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave

open Finset Averaging Batch.Pool Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W A : Type} {n h N Q : Nat} (D : Cells P W n h N Q)
    (f : Pool.Delivery P W n h N → Bool × Fin h → A)

def row (i j : Fin Q) : Row A :=
  if i < j then Batch.idle
  else plan (fun b l ↦ route D f i j (b, l)) 0

def compile : Sampler A where
  challenges := Q * Q
  layers := h
  active _ := h
  table t :=
    if ok : t < Q * Q then
      row D f ⟨t / Q, (grid_coords ok).1⟩ ⟨t % Q, (grid_coords ok).2⟩
    else Batch.idle

theorem at_pair (i j : Fin Q) :
    (compile D f).table (i.val * Q + j.val) = row D f i j := by
  simp only [compile, dite_eq_left (grid_lt i.isLt j.isLt)]
  congr 1
  · exact Fin.ext (grid_div i.val j.isLt)
  · exact Fin.ext (grid_mod i.val j.isLt)

theorem allows {ok : A → Prop} (legal : ∀ C d, ok (f C d)) :
    (compile D f).Allows ok := by
  have good (i j : Fin Q) (d : Bool × Fin h) : ok (route D f i j d) := by
    unfold route
    split <;> apply legal
  intro t ht l _
  change t < Q * Q at ht
  simp only [compile, dite_eq_left ht, row]
  split
  · simp [Batch.idle, Row.slot, Slot.Allows]
  · apply Row.allows
    · intro r hr
      simp only [plan, dite_eq_left hr, Slot.Allows]
      exact good _ _ _
    · intro r hr
      simp only [plan, dite_eq_left hr, Slot.Allows]
      exact good _ _ _

theorem row_rate (H : A → Bool → ℝ) (i j : Fin Q) (b : Bool) :
    (∑ l ∈ range (2*h), prob H ((row D f i j).slot h h l) b) / (2 * (h : ℝ)) =
      cell D (fun C d ↦ H (f C d)) i j b := by
  by_cases gt : i < j
  · simp [row, gt, Batch.idle, Row.slot, prob, cell]
  simp only [row, cell, ite_eq_right gt, avg, uniform, sum_range_one, Nat.cast_one, mul_one]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [Row.slot, plan]
  split_ifs <;> simp [prob, route] <;> split <;> rfl

theorem sum_pair (Q : Nat) (g : Nat → ℝ) :
    (∑ t ∈ range (Q*Q), g t) = ∑ i : Fin Q, ∑ j : Fin Q, g (i.val*Q+j.val) := by
  rw [← sum_grid, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]

theorem compile_prob (H : A → Bool → ℝ) (b : Bool) :
    (compile D f).prob H b = board (cell D (fun C d ↦ H (f C d))) b := by
  unfold Sampler.prob uniform
  change (∑ t ∈ range (Q*Q), ∑ l ∈ range (2*h), prob H (((compile D f).table t).slot h h l) b) /
    (2 * ((Q*Q : Nat) : ℝ) * h) = _
  rw [sum_pair]
  simp only [at_pair, board, average, ← row_rate D f H, ← sum_div, div_div]
  congr 1
  push_cast
  ring

def key (C : Pool.Delivery P W n h N) (d : Bool × Fin h) :=
  (C.context d.1 d.2).nike true

def message (C : Pool.Delivery P W n h N) (d : Bool × Fin h) :=
  (C.context d.1 d.2).se

def nike := compile D key
def se := compile D message

theorem nike_allows : (nike D).Allows (fun B ↦ B.count ≤ N) :=
  allows D key (fun _ _ ↦ le_rfl)

theorem se_allows (len : P.SK → Nat) (same : ∀ x y, len x = len y) :
    (se D).Allows (fun B ↦ B.count ≤ N ∧ B.EqualLength len) :=
  allows D message (fun C d ↦ ⟨le_rfl, C.legal d.1 d.2 len (fun _ ↦ same _ _)⟩)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P W)

theorem nike_prob (b : Bool) :
    (nike D).prob (hkr (tapes S n h N)) b = testH D S b :=
  compile_prob D key _ b

theorem se_prob (b : Bool) :
    (se D).prob (cpa (tapes S n h N)) b = testE D S b :=
  compile_prob D message _ b

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem nike_law (b : Bool) :
    (coins S n h N Q).real {x | runH D b x = true} = (nike D).prob (hkr (tapes S n h N)) b :=
  (testH_law D S b).trans (nike_prob D S b).symm

theorem se_law (b : Bool) :
    (coins S n h N Q).real {x | runE D b x = true} = (se D).prob (cpa (tapes S n h N)) b :=
  (testE_law D S b).trans (se_prob D S b).symm

end Proofs.BeeKEM.Security.Wave
