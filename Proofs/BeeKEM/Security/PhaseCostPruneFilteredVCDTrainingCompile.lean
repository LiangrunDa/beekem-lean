module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (TraceCode TapeCode Primitive every_valid)
open Lottery (RawPolicy FlexPolicy Short)
open Cost (Tick ViewBound)
open BatchFit.Meter (Codes Fast)
open Pack.Keyed.Meter (Routine)
open Pack.Meter (Slicer)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)

open Prune.Meter (unionCost union_within union_poly lookup_bound onlineCost)

variable {m q B W t p b u : Nat} {C : Plan m q B W}
    (P : Suite) (h k : Nat) (D : BatchFit.Meter.Code C)
    {Y : Fin t → Trace m} {T : Online m q B} (R : Pack.Meter.Routine T)
    (ok : T = Training.union C k Y)

def online : Routine (install P h C.pos C.field (Training.union C k Y)) where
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

variable (V : Tick (BatchFit.Meter.Code C)) (A : Tick (Fin t → Trace m)) (same : A.value = Y)

include same in
theorem union_eq :
    let labels := V.value.label k t A.value
    (C.field.data A.value (fun j ↦ labels.value[j.val]) (Common.all m)).unionTable =
      Training.union C k Y := by
  simp only [V.value.correct,Vector.getElem_ofFn,same]
  rfl

def compile : Tick (Routine (install P h C.pos C.field (Training.union C k Y))) :=
  let labels := V.value.label k t A.value
  let tbl := Prune.Meter.union V.value.field A.value (fun j ↦ labels.value[j.val])
  ⟨online P h k V.value tbl.value (union_eq k V A same),
    V.steps+A.steps+labels.steps+tbl.steps+7⟩

def price (m q t B W p b : Nat) :=
  let c := unionCost m q t B W p
  p+b+p+c+7+onlineCost m q p c

theorem compile_steps (load : V.steps ≤ p) (fast : V.value.Within k t p)
    (read : A.steps ≤ b) (len : TraceCode.Sized q A.value) :
    (compile P h k V A same).steps ≤ price m q t B W p b := by
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.add_le_add_right _ 7
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add load read) (fast.label _ len))
    (union_within V.value.field _ _ fast.field len).1

theorem compile_within (fast : V.value.Within k t p) (b : Nat) :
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
  let c := union_poly pm pq pt pB.clog_two pW pp
  let out := ((Slicer.price_poly pq).add (PolyBound.const 1)).add
    (Traffic.Guard.price_poly pm pq (pp.add c))
  ((((pp.add pb).add pp).add c).add (PolyBound.const 7)).add out

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
