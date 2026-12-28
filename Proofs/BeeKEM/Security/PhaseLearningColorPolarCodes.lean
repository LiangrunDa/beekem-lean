module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarWeights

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

open Joint.Meter.Color.Program (pack pack_value packCost pack_steps)

variable (D : Feature.Program F)

def pairCode (R : Nat) (X : Matrix m q n) (a : Fin n) :
    Tick (Fin (2*Neighborhood.size m q R)) :=
  let hi := (coords m q).filter (X a true)
  let lo := (coords m q).filter (X a false)
  let b := decide (hi.length ≤ lo.length)
  let pick := pack R (if b then hi else lo)
  ⟨finProdFinEquiv (finTwoEquiv.symm b,pick.value),pick.steps+32*span m q+14⟩

theorem pairCode_value (R : Nat) (F : Feature m q W) (k : Nat)
    (Y : Fin n → Trace m) (a : Fin n) :
    (pairCode R (matrix F k Y) a).value = short F k R Y a := by
  have eq : (if side F k Y a then row F k Y a true else row F k Y a false) =
      row F k Y a (side F k Y a) := by cases side F k Y a <;> rfl
  simp only [pairCode,pack_value]
  change finProdFinEquiv (finTwoEquiv.symm (side F k Y a),Labeling.encodeList R
    (if side F k Y a then row F k Y a true else row F k Y a false)) = _
  rw [eq]
  rfl

def pairCost (m q R : Nat) := packCost m q R + 32 * span m q + 14

theorem pairCode_steps (R : Nat) (X : Matrix m q n) (a : Fin n) :
    (pairCode R X a).steps ≤ pairCost m q R := by
  apply Nat.add_le_add_right _ 14
  apply Nat.add_le_add_right _ (32*span m q)
  apply pack_steps
  split <;> exact (List.length_filter_le _ _).trans (Labeling.length_coords _ _).le

def quickCode (R : Nat) : BatchFit.Meter.Code (quick F R) where
  field := D
  label k n Y :=
    let bits := prepare D k Y
    let out := Cost.Path.table (pairCode R bits.value)
    ⟨Vector.ofFn out.value,bits.steps+out.steps+4*n+5⟩
  correct k n Y := by simp only [table_value,prepare_value,pairCode_value]; rfl

def quickCost (m q W n p R : Nat) :=
  price m q W n p + fillBound n (pairCost m q R) + 4*n + 5 + p

theorem quick_within (R k n : Nat) (fast : D.Within p) :
    (quickCode D R).Within k n (quickCost m q W n p R) := by
  constructor
  · exact fun t xs l v ↦ (fast t xs l v).trans (Nat.le_add_left _ _)
  intro Y len
  apply le_trans _ (Nat.le_add_right _ p)
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add_right _ (4*n)
  exact Nat.add_le_add (prepare_steps D k Y fast len) (table_steps (pairCode_steps R _))

theorem quick_poly {m q W n p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pw : Short W) (pn : PolyBound n) (pp : PolyBound p) (R : Nat) :
    PolyBound (fun z ↦ quickCost (m z) (q z) (W z) (n z) (p z) R) :=
  let w := width_poly pm pq
  let r := PolyBound.const R
  let digit := ((PolyBound.const 3).mul w).add (PolyBound.const 9)
  let digits := ((fill_poly r digit).add ((PolyBound.const 10).mul r)).add (PolyBound.const 3)
  let charge := (digits.add ((PolyBound.const 32).mul w)).add (PolyBound.const 14)
  ((((price_poly pm pq pw pn pp).add (fill_poly pn charge)).add
    ((PolyBound.const 4).mul pn)).add (PolyBound.const 5)).add pp

def coverCode (B : Nat) (pos : 0 < B) : BatchFit.Meter.Code (cover F B pos) where
  field := D
  label k n Y :=
    let bits := prepare D k Y
    let out := iterate bits.value B
    ⟨Vector.ofFn (fun i ↦ ⟨(out.value i - 1) % B,Nat.mod_lt _ pos⟩),
      bits.steps+out.steps+9*n+6*span m q+8⟩
  correct k n Y := by simp only [prepare_value,iterate_value]; rfl

def coverCost (m q W n p B : Nat) :=
  price m q W n p + (1+B*(roundCost m q n+4)) + 9*n + 6*span m q + 8 + p

theorem cover_within (pos : 0 < B) (k n : Nat) (fast : D.Within p) :
    (coverCode D B pos).Within k n (coverCost m q W n p B) := by
  constructor
  · exact fun t xs l v ↦ (fast t xs l v).trans (Nat.le_add_left _ _)
  intro Y len
  apply le_trans _ (Nat.le_add_right _ p)
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add_right _ (6*span m q)
  apply Nat.add_le_add_right _ (9*n)
  exact Nat.add_le_add (prepare_steps D k Y fast len) (iterate_steps _ B)

theorem cover_poly {m q W n p B : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pw : Short W) (pn : PolyBound n) (pp : PolyBound p) (pb : PolyBound B) :
    PolyBound (fun z ↦ coverCost (m z) (q z) (W z) (n z) (p z) (B z)) :=
  let iter := (PolyBound.const 1).add (pb.mul ((round_poly pm pq pn).add (PolyBound.const 4)))
  (((((price_poly pm pq pw pn pp).add iter).add ((PolyBound.const 9).mul pn)).add
    ((PolyBound.const 6).mul (width_poly pm pq))).add (PolyBound.const 8)).add pp

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Meter
