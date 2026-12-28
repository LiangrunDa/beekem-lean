module

public import Proofs.BeeKEM.Security.PhaseCostBatchIndex
public import Proofs.BeeKEM.Security.PhaseLearningBatchPlan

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

variable {m q B W p u t k b : Nat} {C : BatchFit.Plan m q B W}

structure Code (C : BatchFit.Plan m q B W) where
  field : Feature.Program C.field
  label : (k t : Nat) → (Fin t → Trace m) → Tick (Vector (Fin B) t)
  correct : ∀ k t Y, (label k t Y).value = Vector.ofFn (C.label k t Y)

structure Code.Within (D : Code C) (k t p : Nat) : Prop where
  field : D.field.Within p
  label : ∀ Y : Fin t → Trace m, TraceCode.Sized q Y → (D.label k t Y).steps ≤ p

def assigned (D : Code C) (k : Nat) (Y : Fin t → Trace m) : Tick (Cache m q B) :=
  let row := D.label k t Y
  let out := train D.field Y row.value
  ⟨out.value,row.steps+out.steps+3⟩

theorem assigned_value (D : Code C) (k : Nat) (Y : Fin t → Trace m) :
    (assigned D k Y).value = (C.field.data Y (C.label k t Y) (Common.all m)).train :=
  train_value D.field Y _ (D.correct k t Y)

theorem assigned_steps {D : Code C} (cost : D.Within k t p) (Y : Fin t → Trace m)
    (len : TraceCode.Sized q Y) :
    (assigned D k Y).steps ≤ p+trainCost m q t B W p+3 :=
  Nat.add_le_add_right (Nat.add_le_add (cost.label Y len)
    (train_steps D.field Y _ cost.field len)) 3

variable (P : Suite) (h k : Nat)
    (D : Code C) (T : Cache m q B) {Y : Fin t → Pair m} (ok : T = (data C k Y).train)

def install : Routine (BatchFit.learn P h C k Y) where
  slice := Slicer.through
  use := Compile.unrestricted m
  initial i u _ := ⟨T.initial[i.val][u.val],4⟩
  read i s _ _ xs :=
    let w := D.field.run s xs
    let valid := Teach.Closure.Meter.lookup T i s w.value
    ⟨valid.value,w.steps+valid.steps+4⟩
  initial_value i a _ := by rw [ok]; rfl
  read_value i s _ _ xs := by simp only [ok,lookup_value,D.field.value,BatchFit.learn]

def online (q t W p : Nat) := Slicer.price q+p+readPrice (t*2) W+4

theorem install_within (fast : D.field.Within p) (cap : online q t W p ≤ u) :
    (install P h k D T ok).Within u where
  slice s xs len views := (Slicer.through_within s xs len views).trans
    (le_trans (by unfold online; omega) cap)
  use _ _ := (show 1 ≤ online q t W p by unfold online; omega).trans cap
  initial _ _ _ := (show 4 ≤ online q t W p by unfold online; omega).trans cap
  read i s _ _ xs len views := by
    subst T
    refine le_trans ?_ cap
    apply Nat.add_le_add_right _ 4
    apply Nat.add_le_add _ (lookup_steps (data C k Y) i s _)
    exact (fast s xs len views).trans (Nat.le_add_left _ _)

variable (V : Tick (Code C)) (A : Tick (Fin t → Pair m)) (same : A.value = Y)

include same in
theorem cache_value : (assigned V.value k (filterBoth k A.value).value).value =
    (data C k Y).train := by
  rw [assigned_value,filterBoth_value,same]
  rfl

def compile : Tick (Routine (BatchFit.learn P h C k Y)) :=
  let logs := filterBoth k A.value
  let done := assigned V.value k logs.value
  ⟨install P h k V.value done.value (cache_value k V A same),
    V.steps+A.steps+logs.steps+done.steps+6⟩

def price (m q t B W p b : Nat) :=
  p+b+filterCost q t+(p+trainCost m q (t*2) B W p+3)+6+online q t W p

theorem compile_steps (load : V.steps ≤ p) (fast : V.value.Within k (t*2) p)
    (read : A.steps ≤ b) (len : ∀ i, Sized q (A.value i)) :
    (compile P h k V A same).steps ≤ price m q t B W p b :=
  (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add load read)
    (filterBoth_steps k len)) (assigned_steps fast _ (filterBoth_log k len))) 6).trans
    (Nat.le_add_right _ _)

theorem compile_within (fast : V.value.Within k (t*2) p) (b : Nat) :
    (compile P h k V A same).value.Within (price m q t B W p b) :=
  install_within P h k V.value _ (cache_value k V A same) fast.field (Nat.le_add_left _ _)

theorem price_poly {m q t B W p b : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) (pp : PolyBound p) (pb : PolyBound b) :
    PolyBound (fun z ↦ price (m z) (q z) (t z) (B z) (W z) (p z) (b z)) :=
  let rows := pt.mul (PolyBound.const 2)
  let cost := (pp.add (train_poly pm pq rows pB pW pp)).add (PolyBound.const 3)
  let check := (((Slicer.price_poly pq).add pp).add (read_poly rows pW)).add (PolyBound.const 4)
  ((((pp.add pb).add (filter_poly pq pt)).add cost).add (PolyBound.const 6)).add check

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter
