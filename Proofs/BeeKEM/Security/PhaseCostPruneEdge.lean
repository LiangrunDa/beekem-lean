module

public import Proofs.BeeKEM.Security.PhaseLearningPruneSupported
public import Proofs.BeeKEM.Security.PhaseCostManyFamily
public import Proofs.BeeKEM.Security.PhaseLearningColorCostSheet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Cost (Tick)
open HeldOut (Trace)
open Learning.Meter (TraceCode)
open Lottery (Short)

open Joint.Meter
open Pack.Labeling (coords)
open Cost (someOf someOf_steps scanBound scan_poly)
open Select.Meter.Log (some_value)
open Neighborhood (Coord)

variable {m q W n p : Nat} {F : Feature m q W}

def conflict (W : Nat) (x y : Color.Entry m q) :=
  y.low && (tag W y.site == tag W x.site) && !x.high

def pair (W : Nat) (s t : Color.Sheet m q) (a : Coord m q) : Tick Bool :=
  ⟨conflict W (s a) (t a) || conflict W (t a) (s a), 2 * Nat.clog 2 W + 38⟩

variable (D : Feature.Program F) (k : Nat) (Y : Fin n → Trace m)

def check (a b : Fin n) : Tick Bool :=
  let L := Color.load D k (Y a)
  let R := Color.load D k (Y b)
  let compare := someOf (coords m q) (pair W L.value R.value)
  ⟨compare.value,L.steps+R.steps+compare.steps+5*Color.width m q+12⟩

theorem check_value (a b : Fin n) :
    (check D k Y a b).value = edge F k (Y a) (Y b) := by
  simp only [check,some_value,Color.load_value]
  rfl

def checkCost (m q W p : Nat) :=
  Color.loadCost m q p + Color.loadCost m q p +
    scanBound (Color.width m q) (2 * Nat.clog 2 W + 38) + 5 * Color.width m q + 12

theorem check_steps (fast : D.Within p) (len : TraceCode.Sized q Y) (a b : Fin n) :
    (check D k Y a b).steps ≤ checkCost m q W p := by
  apply Nat.add_le_add_right _ 12
  apply Nat.add_le_add_right _ (5 * Color.width m q)
  apply Nat.add_le_add
  · exact Nat.add_le_add (Color.load_steps D k _ fast (len a).1 (len a).2)
      (Color.load_steps D k _ fast (len b).1 (len b).2)
  · exact someOf_steps (Pack.Labeling.length_coords _ _).le (fun _ _ ↦ le_rfl)

theorem check_poly {m q W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ checkCost (m z) (q z) (W z) (p z)) :=
  let read := Color.load_poly pm pq pp
  let n := Color.width_poly pm pq
  let fee := ((PolyBound.const 2).mul pW).add (PolyBound.const 38)
  (((read.add read).add (scan_poly n fee)).add ((PolyBound.const 5).mul n)).add
    (PolyBound.const 12)

def program (D : Feature.Program F) : Many.Meter.Program (rule F) where
  field := D
  run k _ Y := check D k Y
  correct k _ Y := check_value D k Y

theorem program_within (n : Nat) (fast : D.Within p) :
    (program D).Within k n (p+checkCost m q W p) where
  field s xs l v := (fast s xs l v).trans (Nat.le_add_right _ _)
  run Y len a b := (check_steps D k Y fast len a b).trans (Nat.le_add_left _ _)

def compiler {m q W : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pW : PolyBound W) :
    Many.Meter.Compiler (m := m) (q := q) (W := W) (fun _ ↦ rule) where
  make _ := program
  poly _ _ _ pp := ⟨_,pp.add (check_poly pm pq pW.clog_two pp),
    fun _ {_} D k fast ↦ program_within D k _ fast⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter
