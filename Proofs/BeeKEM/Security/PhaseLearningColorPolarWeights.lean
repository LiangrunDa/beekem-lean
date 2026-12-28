module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarMatrix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Meter

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Pack.Labeling (coords mem_coords coor)
open Joint (Pair combine)

variable {m q n W k R B : Nat} {F : Feature m q W} {pool : Set (Trace m)}
    {Y : Fin n → Trace m} {x y : Trace m} {c : Coord m q} {b : Bool}
open Cost (Tick scanBound scan_poly)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Joint.Meter.Color (Sheet width width_poly load load_steps load_value loadCost load_poly)
open Lottery (Short)

variable {p : Nat}

abbrev span (m q : Nat) := Joint.Meter.Color.width m q

def panel (X : Matrix m q n) : Board (Coord m q) n :=
  ⟨fun c a ↦ X a true c || X a false c,fun c a ↦ X a true c⟩

variable (X : Matrix m q n) (v : Fin n → Nat)

theorem weight_bound (xs : List (Coord m q)) (i : Fin n) :
    (panel X).play (Board.initial v) xs i ≤ 2^xs.length := by
  have le : (panel X).count i xs ≤ xs.length := List.length_filter_le _ _
  apply ((panel X).play_bound (Board.initial v) i xs).trans
  have top := Nat.pow_le_pow_right (by decide : 0 < 2) le
  unfold Board.initial
  split <;> simp [top]

theorem mass_bound (xs : List (Coord m q)) :
    Board.mass ((panel X).play (Board.initial v) xs) < 2^(n + xs.length) := by
  rw [Board.mass,Nat.pow_add]
  apply lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ weight_bound X v xs i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

def turn (c : Coord m q) (w : Fin n → Nat) : Tick (Fin n → Nat) :=
  let lo := Cost.Path.table fun i ↦ ⟨(panel X).tilt c false w i,24⟩
  let hi := Cost.Path.table fun i ↦ ⟨(panel X).tilt c true w i,24⟩
  let yes := (List.ofFn lo.value).sum ≤ (List.ofFn hi.value).sum
  ⟨if yes then hi.value else lo.value,lo.steps+hi.steps+12*n+5⟩

theorem turn_value (c : Coord m q) (w : Fin n → Nat) :
    (turn X c w).value = (panel X).step c w := by
  simp only [turn,table_value,List.sum_ofFn,Board.step,Board.side]
  by_cases h : Board.mass ((panel X).tilt c false w) ≤ Board.mass ((panel X).tilt c true w)
  · rw [decide_eq_true h]
    exact ite_eq_left h
  rw [decide_eq_false h]
  exact ite_eq_right h

def turnCost (n : Nat) := fillBound n 24 + fillBound n 24 + 12*n + 5

theorem turn_steps (c : Coord m q) (w : Fin n → Nat) :
    (turn X c w).steps ≤ turnCost n := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add_right _ (12*n)
  apply Nat.add_le_add <;> apply table_steps <;> exact fun _ ↦ le_rfl

def walk : List (Coord m q) → Tick (Fin n → Nat)
  | [] => ⟨Board.initial v,1⟩
  | c :: xs =>
    let w := walk xs
    let out := turn X c w.value
    ⟨out.value,w.steps+out.steps+4⟩

theorem walk_value (xs : List (Coord m q)) :
    (walk X v xs).value = (panel X).play (Board.initial v) xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih => simp only [walk,turn_value,ih,Board.play]

theorem walk_steps (xs : List (Coord m q)) :
    (walk X v xs).steps ≤ 1+xs.length*(turnCost n+4) := by
  induction xs with
  | nil => simp [walk]
  | cons c xs ih =>
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add ih (turn_steps X c _)) 4

def round (t : Nat) : Tick (Fin n → Nat) :=
  let winner := walk X v (coords m q)
  let out := Cost.Path.table fun i ↦ ⟨if 0 < winner.value i then t+1 else v i,8⟩
  ⟨out.value,winner.steps+out.steps+6*span m q+3⟩

theorem round_value (t : Nat) :
    (round X v t).value = (panel X).update (coords m q) t v := by
  simp only [round,walk_value,table_value]
  rfl

def roundCost (m q n : Nat) :=
  1 + span m q * (turnCost n+4) + fillBound n 8 + 6*span m q + 3

theorem round_steps (t : Nat) : (round X v t).steps ≤ roundCost m q n := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (6*span m q)
  apply Nat.add_le_add
  · simpa only [Labeling.length_coords,span,Joint.Meter.Color.width] using walk_steps X v (coords m q)
  apply table_steps
  exact fun _ ↦ le_rfl

def iterate : Nat → Tick (Fin n → Nat)
  | 0 => ⟨fun _ ↦ 0,1⟩
  | t+1 =>
    let prev := iterate t
    let out := round X prev.value t
    ⟨out.value,prev.steps+out.steps+4⟩

theorem iterate_value (t : Nat) :
    (iterate X t).value = (panel X).rows (coords m q) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate,round_value,ih,Board.rows]

theorem iterate_steps (t : Nat) :
    (iterate X t).steps ≤ 1 + t*(roundCost m q n+4) := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add ih (round_steps X _ t)) 4

theorem round_poly {m q n : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) : PolyBound (fun z ↦ roundCost (m z) (q z) (n z)) :=
  let loop := fill_poly pn (PolyBound.const 24)
  let one := (((loop.add loop).add ((PolyBound.const 12).mul pn)).add
    (PolyBound.const 5)).add (PolyBound.const 4)
  let w := width_poly pm pq
  ((((PolyBound.const 1).add (w.mul one)).add (fill_poly pn (PolyBound.const 8))).add
    ((PolyBound.const 6).mul w)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Meter
