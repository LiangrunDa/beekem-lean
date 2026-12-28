module

public import Proofs.BeeKEM.Security.PhaseCostBatchPlan
public import Proofs.BeeKEM.Security.PhaseLearningPrunePlan
public import Proofs.BeeKEM.Security.PhaseLearningColorPrune
public import Proofs.BeeKEM.Security.PhaseTrafficGuardCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter

open Wide Wide.Select Wide.Select.Common
open Pack.Keyed.Meter (Routine)
open Pack.Meter (Slicer)
open Pack (Feature Online)
open Cost (Tick)
open Lottery (Short)
open HeldOut (Trace)
open Select.Meter.Log (testSome_steps)
open Joint (Pair)
open Joint.Meter (Sized filterBoth filterBoth_value filterBoth_steps filterBoth_log filter_poly
  filterCost PairCode)

variable {m q B W n p u t b : Nat} {C : BatchFit.Plan m q B W}

theorem lookup_bound {F : Feature m q W} (D : Feature.Program F)
    (Y : Fin n → Trace m) (c : Fin n → Fin B) (p : Nat) :
    (union D Y c).value.Within (unionCost m q n B W p) := by
  constructor
  · intro i a
    apply le_trans _ (Nat.le_add_left _ _)
    apply testSome_steps
    exact fun _ ↦ Nat.add_le_add_left (by decide : 6 ≤ 12) _
  · intro i s xs _ _
    apply le_trans _ (Nat.le_add_left _ _)
    apply testSome_steps
    exact fun _ ↦ le_rfl

variable (P : Suite) (h k : Nat) (D : BatchFit.Meter.Code C)
    {Y : Fin t → Pair m} {T : Online m q B} (R : Pack.Meter.Routine T)
    (ok : T = (BatchFit.data C k Y).unionTable)

def online : Routine (Prune.learn P h C k Y) where
  slice := Slicer.through
  use := Compile.unrestricted m
  initial i a _ := (Traffic.Guard.routine R D.field).initial i a
  read i s _ _ xs := (Traffic.Guard.routine R D.field).read i s xs
  initial_value i a _ := by
    rw [(Traffic.Guard.routine R D.field).initial_value,ok]
    rfl
  read_value i s _ _ xs := by
    rw [(Traffic.Guard.routine R D.field).read_value,ok]
    rfl

def onlineCost (m q p c : Nat) := Slicer.price q+1+Traffic.Guard.price m q (p+c)

theorem online_within (fast : D.field.Within p) (table : R.Within u) :
    (online P h k D R ok).Within (onlineCost m q p u) := by
  have cheap : R.Within (p+u) :=
    ⟨fun i a ↦ (table.initial i a).trans (Nat.le_add_left _ _),
      fun i s xs l v ↦ (table.read i s xs l v).trans (Nat.le_add_left _ _)⟩
  have simple : D.field.Within (p+u) :=
    fun s xs l v ↦ (fast s xs l v).trans (Nat.le_add_right _ _)
  have fit := Traffic.Guard.within R D.field cheap simple
  exact ⟨fun s xs l v ↦ (Slicer.through_within s xs l v).trans
      ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ _)),
    fun _ _ ↦ (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _),
    fun i a _ ↦ (fit.initial i a).trans (Nat.le_add_left _ _),
    fun i s _ _ xs l v ↦ (fit.read i s xs l v).trans (Nat.le_add_left _ _)⟩

variable (V : Tick (BatchFit.Meter.Code C)) (A : Tick (Fin t → Pair m)) (same : A.value = Y)

include same in
theorem union_eq :
    let v := (filterBoth k A.value).value
    let labels := V.value.label k (t*2) v
    (C.field.data v (fun j ↦ labels.value[j.val]) (Common.all m)).unionTable =
      (BatchFit.data C k Y).unionTable := by
  simp only [V.value.correct,Vector.getElem_ofFn,filterBoth_value,same]
  rfl

def compile : Tick (Routine (Prune.learn P h C k Y)) :=
  let logs := filterBoth k A.value
  let labels := V.value.label k (t*2) logs.value
  let table := union V.value.field logs.value (fun j ↦ labels.value[j.val])
  ⟨online P h k V.value table.value (union_eq k V A same),
    V.steps+A.steps+logs.steps+labels.steps+table.steps+8⟩

def price (m q t B W p b : Nat) :=
  let c := unionCost m q (t*2) B W p
  p+b+filterCost q t+p+c+8+onlineCost m q p c

theorem compile_steps (load : V.steps ≤ p) (fast : V.value.Within k (t*2) p)
    (read : A.steps ≤ b) (len : ∀ i, Sized q (A.value i)) :
    (compile P h k V A same).steps ≤ price m q t B W p b := by
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add load read) (filterBoth_steps k len))
      (fast.label _ (filterBoth_log k len))
  · exact (union_within V.value.field _ _ fast.field (filterBoth_log k len)).1

theorem compile_within (fast : V.value.Within k (t*2) p) (b : Nat) :
    (compile P h k V A same).value.Within (price m q t B W p b) := by
  have fit := online_within P h k V.value _ (union_eq k V A same) fast.field
    (lookup_bound V.value.field _ _ p)
  exact ⟨fun s xs l v ↦ (fit.slice s xs l v).trans (Nat.le_add_left _ _),
    fun a j ↦ (fit.use a j).trans (Nat.le_add_left _ _),
    fun i a x ↦ (fit.initial i a x).trans (Nat.le_add_left _ _),
    fun i s x y xs l v ↦ (fit.read i s x y xs l v).trans (Nat.le_add_left _ _)⟩

theorem price_poly {m q t B W p b : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) (pp : PolyBound p) (pb : PolyBound b) :
    PolyBound (fun z ↦ price (m z) (q z) (t z) (B z) (W z) (p z) (b z)) :=
  let c := union_poly pm pq (pt.mul (PolyBound.const 2)) pB.clog_two pW pp
  let out := ((Slicer.price_poly pq).add (PolyBound.const 1)).add
    (Traffic.Guard.price_poly pm pq (pp.add c))
  (((((pp.add pb).add (filter_poly pq pt)).add pp).add c).add (PolyBound.const 8)).add out

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter
