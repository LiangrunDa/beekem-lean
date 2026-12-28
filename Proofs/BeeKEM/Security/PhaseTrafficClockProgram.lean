module

public import Proofs.BeeKEM.Security.PhaseTrafficClockWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

open Pack.Meter (Slicer)

section One
variable {m q : Nat}

def tally (x : User m) : List (Query (User m)) → Tick Nat
  | [] => ⟨0,1⟩
  | a :: xs =>
    let z := tally x xs
    ⟨if issuedBy x a then z.value + 1 else z.value,z.steps+8⟩

theorem tally_value (x : User m) (xs : List (Query (User m))) :
    (tally x xs).value = tick x xs := by
  unfold tick
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases seen : issuedBy x a <;> simp [tally,seen,ih]

theorem tally_steps (x : User m) (xs : List (Query (User m))) :
    (tally x xs).steps ≤ 8*xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [tally,List.length_cons]
    dsimp only
    omega

def read (q : Nat) (xs : List (Query (User m))) : Tick (Fin (width m q)) :=
  let z := Feature.splitLast xs
  match z.value.2 with
  | some (.update x _) =>
    let a := tally x xs
    ⟨encode q (x,a.value),z.steps+a.steps+12⟩
  | _ => ⟨0,z.steps+4⟩

theorem read_value (i : Wide.Slot q) (xs : List (Query (User m))) :
    (read q xs).value = (field m q).get i xs := by
  simp only [read,Feature.splitLast_value,field]
  cases xs.getLast? with
  | none => rfl
  | some a =>
    cases a <;> try rfl
    simp [tally_value]

def fieldCode (m q : Nat) : Feature.Program (field m q) :=
  ⟨fun _ ↦ read q,read_value⟩

theorem read_steps {xs : List (Query (User m))} (len : xs.length ≤ q+1) :
    (read q xs).steps ≤ 13*(q+1)+15 := by
  have h := Feature.splitLast_steps xs
  simp only [read]
  split
  · rename_i x n _
    have b := tally_steps x xs
    dsimp only
    omega
  dsimp only
  omega

def classify (q : Nat) (t : Trace m) : Tick (Fin (width m q)) :=
  let a := Learning.Teach.Meter.Group.locate q t
  match a.value with
  | none => ⟨0,a.steps+2⟩
  | some j =>
    let xs := Slicer.through.take j t.log
    let z := read q xs.value
    ⟨z.value,a.steps+xs.steps+z.steps+7⟩

theorem classify_value (q : Nat) (t : Trace m) : (classify q t).value = group q t := by
  simp only [classify,Learning.Teach.Meter.Group.locate_value,group]
  cases Learning.Teach.Meter.Group.target q t with
  | none => rfl
  | some j =>
    dsimp only
    rw [Slicer.through.value,read_value j]

def code (m q : Nat) : Shard.Meter.Program (rule m q) :=
  ⟨fieldCode m q,classify q,classify_value q⟩

def price (q : Nat) := Learning.Teach.Meter.Group.locateCost q + Slicer.price q + (13*(q+1)+15) + 7

theorem code_steps (m q : Nat) : (code m q).Within (price q) := by
  constructor
  · intro _ xs len _
    exact (read_steps len).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  intro t len bounds
  have first := Learning.Teach.Meter.Group.locate_steps t len
  change (classify q t).steps ≤ _
  simp only [classify,price]
  split
  · dsimp only
    omega
  rename_i i _
  have portion := Slicer.through_within i _ len bounds
  have short := (Slicer.through.limits i t.log len bounds).1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add first portion)
    (read_steps short)) 7

end One

variable {bits m q N : Nat → Nat}

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  ((pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)

theorem price_poly (pq : PolyBound q) : PolyBound (fun z ↦ price (q z)) :=
  (((Learning.Teach.Meter.Group.locate_poly pq).add (Slicer.price_poly pq)).add
    (((PolyBound.const 13).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 15))).add
    (PolyBound.const 7)

def rules (bits m q N : Nat → Nat) :
    Shard.Rules bits m q N (fun z ↦ width (m z) (q z)) (fun z ↦ width (m z) (q z)) :=
  fun z _ _ ↦ rule (m z) (q z)

def programs (bits m q N : Nat → Nat) : Shard.Meter.Programs (rules bits m q N) :=
  fun z _ _ ↦ ⟨code (m z) (q z),2⟩

theorem ready (bits m N : Nat → Nat) (pq : PolyBound q) :
    Shard.Meter.Ready (programs bits m q N) := by
  refine ⟨_,price_poly pq,?_⟩
  intro z _ _ _
  exact ⟨(show 2 ≤ 7 by decide).trans (Nat.le_add_left _ _),code_steps _ _⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows
