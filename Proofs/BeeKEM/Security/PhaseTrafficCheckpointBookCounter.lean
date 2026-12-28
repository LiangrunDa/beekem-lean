module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryFixedFamily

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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

inductive Event where
  | compromise
  | added
  | removed
  | read
  | recipient
deriving DecidableEq

def Event.test (x : User m) : Event → Query (User m) → Bool
  | .compromise, .compromise y _ => x == y
  | .added, .add _ y e | .removed, .remove _ y e => decide (x = y ∧ 0 < e)
  | .read, .challenge y .. | .read, .reveal y _ | .recipient, .deliver _ _ y => x == y
  | _, _ => false

structure Rule (q : Nat) where
  trigger : Event
  hits : Fin (q+2)
  delay : Fin (q+2)

abbrev Plan (m q : Nat) := Vector (Rule q) (m+1)

def since (e : Event) (x : User m) : Nat → List (Query (User m)) → Nat
  | 0, xs => tick x xs
  | _+1, [] => 0
  | d+1, r :: rs => since e x (if e.test x r then d else d+1) rs

variable {P : Plan m q} {trigger : Event}

theorem since_le : since trigger x d qs ≤ qs.length := by
  induction qs generalizing d with
  | nil => cases d <;> simp [since,tick]
  | cons r rs ih =>
    cases d with
    | zero => exact List.countP_le_length (p := issuedBy x)
    | succ d => rw [since]; exact ih.trans (Nat.le_succ _)

theorem since_empty (few : qs.countP (trigger.test x) < d) : since trigger x d qs = 0 := by
  induction qs generalizing d with
  | nil => cases d <;> simp_all [since]
  | cons r rs ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [since]
      apply ih
      rw [List.countP_cons] at few
      split <;> simp_all

theorem since_prefix (sub : qs <+: ys) : since trigger x d qs ≤ since trigger x d ys := by
  obtain ⟨tail,rfl⟩ := sub
  induction qs generalizing d with
  | nil => cases d <;> simp [since,tick]
  | cons r rs ih =>
    cases d with
    | zero => rw [since,since,tick,tick,List.countP_append]; exact Nat.le_add_right _ _
    | succ d => rw [List.cons_append,since,since]; exact ih

theorem since_same (weak : List.Forall₂ Weakens qs ys) :
    since trigger x d qs = since trigger x d ys := by
  induction weak generalizing d with
  | nil => rfl
  | cons head tail ih =>
    cases d with
    | zero => exact tick_eq (.cons head tail)
    | succ d =>
      rw [since,since]
      cases head with
      | same => exact ih
      | hide => cases trigger <;> exact ih

def cycles (P : Plan m q) (x : User m) (qs : List (Query (User m))) :=
  since (P.get x).trigger x (P.get x).hits.val qs

def ready (P : Plan m q) (x : User m) (qs : List (Query (User m))) :=
  decide ((P.get x).delay.val < cycles P x qs)

def after (P : Plan m q) (t : Trace m) (x : User m) (i : Wide.Slot q) : Prop :=
  ready P x (throughRow i t.log) = true

theorem ready_prefix (sub : qs <+: ys) (yes : ready P x qs = true) : ready P x ys = true := by
  exact decide_eq_true ((of_decide_eq_true yes).trans_le (since_prefix sub))

theorem after.later (ok : after P t x i) (serial : Serial 1 t.log) (le : i ≤ j) :
    after P t x j := by
  have sub := Pack.through_prefix i (throughRow j t.log)
  rw [Guard.shorter serial (Nat.succ_pos _) le] at sub
  exact ready_prefix sub ok

theorem ready_false (few : qs.countP ((P.get x).trigger.test x) < (P.get x).hits.val) :
    ready P x qs = false := by
  simp [ready,cycles,since_empty few]

def sender : Option (Query (User m)) → Option (User m)
  | some (.update x _) => some x
  | _ => none

def field (P : Plan m q) : Feature m q 2 where
  get _ xs := match sender xs.getLast? with
    | some x => if ready P x xs then 1 else 0
    | _ => 0

theorem hit (serial : Serial 1 t.log) (up : Query.update x (i.val+1) ∈ t.log) :
    label (field P) t i = 1 ↔ after P t x i := by
  simp [Names.label,field,sender,after,(serial.last_update x).mpr up]

theorem stable (P : Plan m q) : Stable (field P) := by
  intro i xs ys weak
  suffices h : sender xs.getLast? = sender ys.getLast? by
    simp only [field,h]
    cases sender ys.getLast? with
    | none => rfl
    | some x =>
      have equal : ready P x xs = ready P x ys := by rw [ready,ready,cycles,cycles,since_same weak]
      exact congrArg (fun b : Bool ↦ if b then (1 : Fin 2) else 0) equal
  induction weak with
  | nil => rfl
  | cons head tail ih =>
    cases tail with
    | nil => cases head <;> rfl
    | cons => exact ih

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
