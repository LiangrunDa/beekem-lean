module

public import Proofs.BeeKEM.Security.PhaseCostJointFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Joint (Pair combine)
open Pack (Feature Labeling)
open Pack.Labeling (Cache)
open Teach.Closure.Meter (Store Represents precompute precompute_steps prePrice indexPrice index_poly
  compile_value compile_steps lookup_value lookup_steps readPrice read_poly)
open Joint.Meter (Sized filterBoth filterBoth_value filterBoth_steps filterBoth_log filter_poly
  filterCost PairCode)

variable {m q B W t p : Nat} {F : Feature m q W} (D : Feature.Program F)

def entry (F : Feature m q W) (a : Fin B) : Teach.Plan m q B W where
  pos := Nat.zero_lt_of_lt a.isLt
  field := F
  keep _ := true
  group _ := a

def item (a : Fin B) : Teach.Meter.Code (entry F a) :=
  ⟨D,fun _ ↦ ⟨true,1⟩,fun _ ↦ ⟨a,2⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem item_within (a : Fin B) (ok : D.Within p) : (item D a).Within (p+2) where
  field s xs l h := (ok s xs l h).trans (Nat.le_add_right _ 2)
  keep _ _ _ := (show 1 ≤ p+2 by omega)
  group _ _ _ := Nat.le_add_left _ _

variable (Y : Fin t → Trace m) (L : Vector (Fin B) t)

def index : Tick (Store m q B W t) :=
  Cost.Path.table fun i ↦ precompute (item D L[i.val]) (Y i)

theorem represents {labels : Fin t → Fin B} (ok : L = Vector.ofFn labels) :
    Represents (index D Y L).value (F.data Y labels (Common.all m)) := by
  subst L
  have right (i : Fin t) := Teach.Closure.Meter.represents (item D (labels i)) Y
  have read (i : Fin t) : (index D Y (Vector.ofFn labels)).value i =
      (Teach.Closure.Meter.index (item D (labels i)) Y).value i := by
    simp only [index,Teach.Closure.Meter.index,table_value]
    rw [Vector.getElem_ofFn]
  constructor
  · intro i
    rw [read]
    exact (right i).group i
  · intro i s
    rw [read]
    exact (right i).view i s
  · intro i s
    rw [read]
    exact (right i).target i s
  · intro i j s
    rw [read]
    exact (right i).prior i j s
  · intro i j u
    rw [read]
    exact (right i).initial i j u

theorem index_steps (fast : D.Within p) (len : TraceCode.Sized q Y) :
    (index D Y L).steps ≤ indexPrice m q t (p+2) :=
  table_steps fun i ↦ precompute_steps _ (item_within D _ fast) (Y i) (len i).1 (len i).2

def train : Tick (Cache m q B) :=
  let input := index D Y L
  let cache := Teach.Closure.Meter.compile input.value
  ⟨cache.value,input.steps+cache.steps+3⟩

theorem train_value {labels : Fin t → Fin B} (ok : L = Vector.ofFn labels) :
    (train D Y L).value = (F.data Y labels (Common.all m)).train :=
  compile_value _ (represents D Y L ok)

def trainCost (m q t B W p : Nat) :=
  indexPrice m q t (p+2)+Teach.Closure.Meter.price m q t B W+3

theorem train_steps (fast : D.Within p) (len : TraceCode.Sized q Y) :
    (train D Y L).steps ≤ trainCost m q t B W p :=
  Nat.add_le_add_right (Nat.add_le_add (index_steps D Y L fast len) (compile_steps _)) 3

theorem train_poly {m q t B W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ trainCost (m z) (q z) (t z) (B z) (W z) (p z)) :=
  ((index_poly pm pq pt (pp.add (PolyBound.const 2))).add
    (Teach.Closure.Meter.price_poly pm pq pt pB pW)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter
