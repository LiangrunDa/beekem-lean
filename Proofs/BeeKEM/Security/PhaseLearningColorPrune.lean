module

public import Proofs.BeeKEM.Security.PhaseLearningColorUnion
public import Proofs.BeeKEM.Security.PhaseLearningColorCostSignal
public import Proofs.BeeKEM.Security.PhaseCostBatchIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling)
open Pack.Labeling (sameLog unionTable)
open Pack.Meter (Routine)
open Cost (Tick)
open Lottery (Short)
open HeldOut (Trace)
open Learning.Meter (TraceCode)
open Teach.Meter (snapshot compareCost)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (testSome testSome_steps testSome_value testBound test_poly)

variable {m q n B W p : Nat} {F : Feature m q W} (D : Feature.Program F)
    (Y : Fin n → Trace m) (c : Fin n → Fin B)

def cache : Tick (Fin n → Teach.Meter.Entry m q B W) :=
  Cost.Path.table fun j ↦ (BatchFit.Meter.item D (c j)).save (Y j)

theorem cache_value : (cache D Y c).value =
    fun j ↦ snapshot (BatchFit.Meter.entry F (c j)) (Y j) := by
  simp only [cache,table_value,Teach.Meter.Code.save_value]

theorem cache_steps (fast : D.Within p) (len : TraceCode.Sized q Y) :
    (cache D Y c).steps ≤ Teach.Meter.Code.trainCost m q n (p+2) :=
  table_steps fun j ↦ Teach.Meter.Code.save_steps _
    (BatchFit.Meter.item_within D _ fast) (Y j) (len j).1 (len j).2

variable {D} (T : Fin n → Teach.Meter.Entry m q B W)

def initBit (i : Fin B) (a : User m) : Tick Bool :=
  testSome n fun j ↦
    let v := T j
    ⟨decide (v.group = i) && v.needs.initial a,compareCost B W+6⟩

def rowBit (i : Fin B) (s : Wide.Slot q) (xs : List (Query (User m))) : Tick Bool :=
  testSome n fun j ↦
    let v := T j
    ⟨decide (v.group = i) && sameLog (Feature.key m (v.tags s)) xs && v.needs.row s,
      compareCost B W+12⟩

def install (ok : T = fun j ↦ snapshot (BatchFit.Meter.entry F (c j)) (Y j)) :
    Routine (F.data Y c (Common.all m)).unionTable where
  initial := initBit T
  read := rowBit T
  initial_value i a := by
    simp only [initBit,testSome_value,ok,snapshot,BatchFit.Meter.entry,unionTable,
      Labeling.need,Feature.data,Vector.getElem_ofFn,Fin.eta,Joint.Meter.Color.least_eq]
    rfl
  read_value i s xs := by
    simp only [rowBit,testSome_value,ok,snapshot,BatchFit.Meter.entry,unionTable,
      Labeling.need,Labeling.view,Feature.data,Feature.cut,Vector.getElem_ofFn,Fin.eta,
      Joint.Meter.Color.least_eq]
    rfl

variable (D)

def union : Tick (Routine (F.data Y c (Common.all m)).unionTable) :=
  let r := cache D Y c
  ⟨install Y c r.value (cache_value D Y c),r.steps+3⟩

def unionCost (m q n B W p : Nat) :=
  Teach.Meter.Code.trainCost m q n (p+2) + 3 + testBound n (compareCost B W+12)

theorem union_within (fast : D.Within p) (len : TraceCode.Sized q Y) :
    (union D Y c).steps ≤ unionCost m q n B W p ∧
      (union D Y c).value.Within (unionCost m q n B W p) := by
  refine ⟨(Nat.add_le_add_right (cache_steps D Y c fast len) 3).trans (Nat.le_add_right _ _),?_⟩
  constructor
  · intro i a
    apply le_trans _ (Nat.le_add_left _ _)
    apply testSome_steps
    intro j
    exact Nat.add_le_add_left (by decide : 6 ≤ 12) _
  intro i s xs _ _
  apply le_trans _ (Nat.le_add_left _ _)
  apply testSome_steps
  exact fun _ ↦ le_rfl

theorem union_poly {m q n B W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pB : Short B) (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ unionCost (m z) (q z) (n z) (B z) (W z) (p z)) :=
  let compare := (PolyBound.add pB pW).add (PolyBound.const 12)
  ((Teach.Meter.Code.train_poly pm pq pn (pp.add (PolyBound.const 2))).add (PolyBound.const 3)).add
    (test_poly pn (compare.add (PolyBound.const 12)))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter
