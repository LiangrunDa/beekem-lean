module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

structure Signs where
  first : Bool
  created : Bool
  added : Bool
  removed : Bool
  rotated : Bool
  read : Bool
  compromised : Bool
  delivered : Bool

namespace Signs

variable {m q : Nat} {xs ys : List (Query (User m))}

def every : Signs := ⟨true,true,true,true,true,true,true,true⟩

def afterRead : Signs := ⟨false,false,false,false,false,true,false,false⟩

def marked (a : Signs) : Option (Query (User m)) → Bool
  | none => a.first
  | some (.create ..) => a.created
  | some (.add ..) => a.added
  | some (.remove ..) => a.removed
  | some (.update ..) => a.rotated
  | some (.challenge ..) | some (.reveal ..) => a.read
  | some (.compromise ..) => a.compromised
  | some (.deliver ..) => a.delivered

theorem keep (a : Signs) (weak : List.Forall₂ Weakens xs ys) :
    a.marked xs.getLast? = a.marked ys.getLast? := by
  induction weak with
  | nil => rfl
  | cons head rest ih =>
    cases rest with
    | nil => cases head <;> rfl
    | cons => exact ih

def bit (a : Signs) (m q : Nat) : Feature m q 2 where
  get _ xs := if a.marked xs.dropLast.getLast? then 1 else 0

theorem stable (a : Signs) : Stable (a.bit m q) := by
  intro i xs ys weak
  simp only [bit,a.keep (Polar.Stagger.tail weak)]

theorem every_one (i : Wide.Slot q) (xs : List (Query (User m))) :
    (every.bit m q).get i xs = 1 := by
  simp only [bit]
  cases xs.dropLast.getLast? with
  | none => rfl
  | some a => cases a <;> rfl

theorem afterRead_one (i : Wide.Slot q) (xs : List (Query (User m))) :
    (afterRead.bit m q).get i xs = 1 ↔
      (∃ u c e, xs.dropLast.getLast? = some (.challenge u c e)) ∨
      (∃ u c, xs.dropLast.getLast? = some (.reveal u c)) := by
  simp only [bit]
  cases xs.dropLast.getLast? with
  | none => simp [marked,afterRead]
  | some a => cases a <;> simp [marked,afterRead]

def routine (a : Signs) (m q : Nat) : Feature.Program (a.bit m q) where
  run _ xs :=
    let here := Feature.splitLast xs
    let earlier := Feature.splitLast here.value.1
    ⟨if a.marked earlier.value.2 then 1 else 0, here.steps+earlier.steps+7⟩
  value _ _ := by simp only [bit,Feature.splitLast_value]

def time (q : Nat) := 10*(q+1)+11

theorem bound (a : Signs) : (a.routine m q).Within (time q) := by
  intro i xs short _
  have one := Feature.splitLast_steps xs
  have two := Feature.splitLast_steps xs.dropLast
  simp only [routine,Feature.splitLast_value,time]
  rw [List.length_dropLast] at two
  omega

section Family

variable {m q : Nat → Nat}

def flags (a : Nat → Nat → Signs) (m q : Nat → Nat) : Flags m q :=
  fun z k ↦ (a z k).bit (m z) (q z)

def programs (a : Nat → Nat → Signs) (m q : Nat → Nat) : Codes (flags a m q) :=
  fun z k ↦ ⟨(a z k).routine (m z) (q z),8⟩

theorem steady (a : Nat → Nat → Signs) : Steady (flags a m q) :=
  fun z k _ ↦ (a z k).stable

theorem timely (a : Nat → Nat → Signs) (pq : PolyBound q) : Fast (programs a m q) := by
  refine ⟨PolyBound.const 2,fun z ↦ time (q z),?_,?_⟩
  · exact ((PolyBound.const 10).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 11)
  intro z k _
  exact ⟨show 8 ≤ 10*(q z+1)+11 by omega,(a z k).bound⟩

end Family

end Signs

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
