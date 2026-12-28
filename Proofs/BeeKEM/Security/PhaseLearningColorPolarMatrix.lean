module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarBudget
public import Proofs.BeeKEM.Security.PhaseCostPruneEdge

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

abbrev Matrix (m q n : Nat) := Fin n → Bool → Coord m q → Bool

def matrix (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) : Matrix m q n := flag F k Y

def mark (W : Nat) (Z : Fin n → Sheet m q) (a : Fin n) (b : Bool) (c : Coord m q) :=
  testSome n fun j ↦
    let u := Z a c
    let v := Z j c
    ⟨if b then Prune.Meter.conflict W v u else Prune.Meter.conflict W u v,
      2 * Nat.clog 2 W + 42⟩

def prepared (W : Nat) (Z : Fin n → Sheet m q) : Tick (Matrix m q n) :=
  let out := Cost.Path.table fun a ↦ Cost.Path.table fun i : Fin 2 ↦
    Cost.Path.table fun j : Fin (Joint.Meter.Color.width m q) ↦
      mark W Z a (finTwoEquiv i) (finSumFinEquiv.symm j)
  ⟨fun a b c ↦ out.value a (finTwoEquiv.symm b) (finSumFinEquiv c),out.steps+5⟩

variable (D : Feature.Program F) (k : Nat) (Y : Fin n → Trace m)

def prepare : Tick (Matrix m q n) :=
  let entries := Cost.Path.table fun i ↦ load D k (Y i)
  let bits := prepared W entries.value
  ⟨bits.value,entries.steps+bits.steps+3⟩

theorem prepare_value : (prepare D k Y).value = matrix F k Y := by
  funext i b c
  simp only [prepare,prepared,table_value,load_value,Equiv.apply_symm_apply,
    Equiv.symm_apply_apply,mark,testSome_value]
  rfl

def price (m q W n p : Nat) :=
  fillBound n (loadCost m q p) +
    (fillBound n (fillBound 2
      (fillBound (Joint.Meter.Color.width m q) (testBound n (2 * Nat.clog 2 W + 42)))) + 5) + 3

theorem prepare_steps (fast : D.Within p) (size : TraceCode.Sized q Y) :
    (prepare D k Y).steps ≤ price m q W n p := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add
  · apply table_steps
    exact fun i ↦ load_steps D k _ fast (size i).1 (size i).2
  apply Nat.add_le_add_right _ 5
  apply table_steps
  intro a
  apply table_steps
  intro b
  apply table_steps
  intro c
  apply testSome_steps
  exact fun _ ↦ le_rfl

theorem price_poly {m q W n p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pw : Short W) (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (W z) (n z) (p z)) :=
  let word := ((PolyBound.const 2).mul pw).add (PolyBound.const 42)
  let row := fill_poly (width_poly pm pq) (test_poly pn word)
  let data := (fill_poly pn (fill_poly (PolyBound.const 2) row)).add (PolyBound.const 5)
  ((fill_poly pn (load_poly pm pq pp)).add data).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Meter
