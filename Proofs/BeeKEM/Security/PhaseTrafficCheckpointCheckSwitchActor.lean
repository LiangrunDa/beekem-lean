module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitch
public import Proofs.BeeKEM.Security.LiveBroadcastCommonMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

namespace Switch

open Live.Wave
open Paths (Path verifyList)

variable {P : Suite} {Ω : Type} {n : Nat}

open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)

abbrev Responses (P : Suite) (n : Nat) := List (Response (User 2) P n)
abbrev State (P : Suite) (n : Nat) := Machine.State (User 2) (Response (User 2) P n)

structure Choice (P : Suite) (n : Nat) where
  reset : Responses P n → Tick Bool
  judge : Responses P n → Tick Bool

def Choice.Within (C : Choice P n) (u : Nat) : Prop :=
  ∀ history, history.length ≤ 32 → (C.reset history).steps ≤ u ∧ (C.judge history).steps ≤ u

variable (spill : Bool) (C : Choice P n)

def schedule : Machine.Routine (User 2) (Response (User 2) P n) where
  front := start spill
  extend hs :=
    let decision := C.reset hs
    ⟨finish decision.value,decision.steps+22⟩
  test := C.judge

def actor : Actor.Code P 2 n (State P n) := Machine.code (schedule spill C)

theorem bound {u : Nat} (ok : C.Within u) :
    (actor spill C).Within 31 (Machine.price 31 (u+22)) := by
  apply Machine.within
  refine ⟨Nat.le_of_ble_eq_true rfl,?_,?_⟩
  · intro hs le
    exact Nat.add_le_add_right (ok hs le).1 22
  intro hs le
  exact (ok hs le).2.trans (Nat.le_add_right _ _)

theorem compiled : (actor spill C).player 31 =
    fun hello ↦ perform (Machine.finish (schedule spill C)) (start spill) [hello] := by
  refine Machine.compiled (schedule spill C) (cap := 18) ?_ le_rfl
  intro hs
  change (finish (C.reset hs).value).length ≤ 18
  cases (C.reset hs).value <;> decide

theorem permitted : Chooses spill ((actor spill C).player 31) := by
  rw [compiled]
  intro initial rs b path
  obtain ⟨hs,rest,eq,tail⟩ := Paths.performed (front := start spill)
    (hist := [.inl (.ready initial)]) (tail := Machine.finish (schedule spill C)) path
  obtain ⟨_,ls,rfl,last⟩ := Paths.performed (front := finish (C.reset hs).value)
    (hist := hs) (tail := fun xs ↦ .stop (C.judge xs).value) tail
  cases last
  exact ⟨_,by simpa only [steps,List.append_nil] using eq⟩

def first (hist : Responses P (n+1)) (pos : Nat) (fallback : Bool) : Tick Bool :=
  match hist[pos]? with
  | some (.inr (some z)) => ⟨z 0,pos+6⟩
  | _ => ⟨fallback,pos+6⟩

theorem first_steps (hist : Responses P (n+1)) (pos : Nat) (fallback : Bool) :
    (first hist pos fallback).steps = pos+6 := by
  unfold first
  split <;> rfl

def bits (P : Suite) (n : Nat) (restoreIfHidden : Bool) (vote : Bool → Bool → Bool) :
    Choice P (n+1) where
  reset hs := first hs 9 restoreIfHidden
  judge hs :=
    let off := if 24 < hs.length then 24 else 16
    let a := first hs off false
    let b := first hs (off+1) false
    ⟨vote a.value b.value,hs.length+a.steps+b.steps+8⟩

theorem bits_steps (P : Suite) (n : Nat) (restoreIfHidden : Bool) (vote : Bool → Bool → Bool) :
    (bits P n restoreIfHidden vote).Within 101 := by
  intro hs le
  simp only [bits,first_steps]
  split <;> omega

theorem bit_choice (restoreIfHidden : Bool) (vote : Bool → Bool → Bool)
    (hs : Responses P (n+1)) {z : Bits (n+1)} (seen : hs[9]? = some (.inr (some z))) :
    ((bits P n restoreIfHidden vote).reset hs).value = z 0 := by
  simp [bits,first,seen]

theorem bit_vote (restoreIfHidden : Bool) (vote : Bool → Bool → Bool)
    (hs : Responses P (n+1)) {off : Nat} {a b : Bits (n+1)}
    (kind : hs.length = 24 ∧ off = 16 ∨ hs.length = 32 ∧ off = 24)
    (left : hs[off]? = some (.inr (some a))) (right : hs[off+1]? = some (.inr (some b))) :
    ((bits P n restoreIfHidden vote).judge hs).value = vote (a 0) (b 0) := by
  have offset : (if 24 < hs.length then 24 else 16) = off := by split <;> omega
  simp only [bits,offset,first,left,right]

theorem bit_reached (spill restoreIfHidden : Bool) (vote : Bool → Bool → Bool)
    (D : Data (User 2) Ω P (n+1)) (f : Transform Ω (n+1))
    (x : Ω) (y : Nat → Bits (n+1)) (w : Nat → Bool) :
    let A := (actor spill (bits P n restoreIfHidden vote)).player 31
    let t := Public.visible ((D.derived f).game.run A 1 w (x,y))
    BeePred t.dag 1 t.log ∧ challengeCount t.log = 2 ∧
    Common.clear 30 (Common.all 2) 1 t = true ∧
    ∃ reset,
      let j := target reset
      t.log = (sample spill reset).log ∧ Concurrent t.dag j (j+1) ∧
      Screen.Marked (j-1) t ∧ Screen.Marked j t :=
  (permitted spill (bits P n restoreIfHidden vote)).run D f x y w

end Switch

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
