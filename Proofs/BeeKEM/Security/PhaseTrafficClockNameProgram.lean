module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

open Pack.Meter (Slicer)
open Learning.Teach.Meter.Group (locate target locate_value locateCost locate_steps locate_poly)
open Oracle.RandomBits (SameTraining)
open Phase.Auto (Cuts)

section One
variable {m q W p : Nat} {F : Feature m q W}

def classify (D : Feature.Program F) (t : Trace m) : Tick (Fin (W+1)) :=
  let a := locate q t
  match a.value with
  | none => ⟨0,a.steps+2⟩
  | some j =>
    let xs := Slicer.through.take j t.log
    let z := D.run j xs.value
    ⟨z.value.succ,a.steps+xs.steps+z.steps+7⟩

theorem classify_value (D : Feature.Program F) (t : Trace m) :
    (classify D t).value = group F t := by
  simp only [classify,locate_value,group]
  cases Learning.Teach.Meter.Group.target q t with
  | none => rfl
  | some j =>
    dsimp only
    rw [Slicer.through.value,D.value]
    rfl

def code (D : Feature.Program F) : Shard.Meter.Program (rule F) :=
  ⟨D,classify D,classify_value D⟩

def price (q p : Nat) := locateCost q + Slicer.price q + p + 7

theorem code_steps {D : Feature.Program F} (ok : D.Within p) :
    (code D).Within (price q p) := by
  constructor
  · intro i xs len views
    exact (ok i xs len views).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  intro t len bounds
  have first := locate_steps t len
  change (classify D t).steps ≤ _
  simp only [classify,price]
  split
  · dsimp only
    omega
  rename_i i _
  have portion := Slicer.through_within i _ len bounds
  have short := Slicer.through.limits i t.log len bounds
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add first portion)
    (ok i _ short.1 short.2)) 7

end One

variable {P : Nat → Suite} {bits m q N W h u : Nat → Nat} {J : Cuts q N}

abbrev Fields (m q W : Nat → Nat) := ∀ z : Nat, Nat → Feature (m z) (q z) (W z)
abbrev Codes (F : Fields m q W) := ∀ z k, Tick (Feature.Program (F z k))

variable {F : Fields m q W}

def Runs (V : Codes F) (u : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → (V z k).steps ≤ u z ∧ (V z k).value.Within (u z)

structure Fast (V : Codes F) : Prop where
  width : PolyBound W
  timed : ∃ u, PolyBound u ∧ Runs V u

theorem price_poly (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (u z)) :=
  (((locate_poly pq).add (Slicer.price_poly pq)).add pu).add (PolyBound.const 7)

def rules (bits N : Nat → Nat) (F : Fields m q W) :
    Shard.Rules bits m q N (fun z ↦ W z+1) W :=
  fun z k _ ↦ rule (F z k)

def programs (bits N : Nat → Nat) (V : Codes F) : Shard.Meter.Programs (rules bits N F) :=
  fun z k _ ↦ ⟨code (V z k).value,(V z k).steps+1⟩

theorem ready (bits N : Nat → Nat) (pq : PolyBound q) {V : Codes F} (ok : Fast V) :
    Shard.Meter.Ready (programs bits N V) := by
  obtain ⟨u,pu,exec⟩ := ok.timed
  refine ⟨_,price_poly pq pu,?_⟩
  intro z k hk _
  obtain ⟨time,rate⟩ := exec z k hk
  exact ⟨Nat.add_le_add (time.trans (Nat.le_add_left _ _)) (by decide),code_steps rate⟩

def base (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (ok : Fast V) : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Classes.base (programs bits N V) pm pq (ok.width.add (PolyBound.const 1)) ok.width
    (ready bits N pq ok)

def directory (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (ok : Fast V) :=
  Filtered.Meter.wrap pm pq (base bits N pm pq V ok)

theorem sameTraining (bits N : Nat → Nat) {J : Cuts q N} (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (ok : Fast V) (i d : Nat) :
    SameTraining (directory bits N pm pq V ok i d).plan J P h :=
  Filtered.Classes.sameTraining (programs bits N V) pm pq (ok.width.add (PolyBound.const 1))
    ok.width (ready bits N pq ok) i d

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
