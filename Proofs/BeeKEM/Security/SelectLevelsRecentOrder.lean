module

public import Proofs.BeeKEM.Security.SelectLevelsRecentCurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {x : Draw P m q h} {hh : 0 < h} {b u : User m} {τ : Tape P}
    {c j l : Nat} {i : Slot q} {p : P.PK}

variable {s : View}

def rotates (t : Transcript (User m)) (j : Nat) :=
  match Roster.eventAt t.log j with
  | some (.update _) => true
  | _ => false

def joins (t : Transcript (User m)) (j : Nat) :=
  match Roster.eventAt t.log j with
  | some (.add _ b) => some b
  | _ => none

def leaves (t : Transcript (User m)) (j : Nat) :=
  match Roster.eventAt t.log j with
  | some (.remove _ b) => some b
  | _ => none

def NoReturn (t : Transcript (User m)) (s : View) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ b, leaves t i = some b → joins t j ≠ some b

def Follows (t : Transcript (User m)) (s : View) : Prop :=
  ∀ i ∈ s, rotates t i = true →
    ((∀ j ∈ s, j < i → rotates t j = false → j ∈ t.dag.past i) ∧
      NoReturn t (s ∩ t.dag.past i)) ∨
    ((∀ j ∈ s, j < i → ∀ b, leaves t j = some b → j ∈ t.dag.past i) ∧
      ∀ j ∈ s, j < i → ∀ d ∈ s, d < i → ∀ b, joins t j = some b → leaves t d ≠ some b)

variable (log : Roster.Aligned v t.dag t.log)
include log

theorem rotates_eq (mem : j ∈ v.seen) : v.net.isUpdate j = rotates t j := by
  rw [rotates,log.event mem,Network.isUpdate,(v.honest j mem).2]
  cases v.ops j <;> rfl

theorem joins_iff (mem : j ∈ v.seen) : (v.net.msg j).Adds b ↔ joins t j = some b := by
  rw [joins,log.event mem,(v.honest j mem).2]
  cases v.ops j <;> simp [Message.Adds,Roster.erase,Action.send,eq_comm]

theorem leaves_iff (mem : j ∈ v.seen) : (v.net.msg j).Removes b ↔ leaves t j = some b := by
  rw [leaves,log.event mem,(v.honest j mem).2]
  cases v.ops j <;> simp [Message.Removes,Roster.erase,Action.send,eq_comm]

theorem noReturn_iff (sub : s ⊆ v.seen) : NoReadd v.net s ↔ NoReturn t s := by
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun j ↦
    forall_congr' fun hj ↦ forall_congr' fun _ ↦ forall_congr' fun b ↦ ?_
  rw [leaves_iff log (sub hi),joins_iff log (sub hj)]

theorem follows_iff (sub : s ⊆ v.seen) : FollowsRemovals v.net s ↔ Follows t s := by
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [rotates_eq log (sub hi),log.graph,noReturn_iff log (inter_subset_left.trans sub)]
  refine imp_congr_right fun _ ↦ or_congr (and_congr ?_ Iff.rfl) (and_congr ?_ ?_)
  · refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
    rw [rotates_eq log (sub hj)]
  · refine forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun _ ↦
      forall_congr' fun b ↦ ?_
    rw [leaves_iff log (sub hj)]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun _ ↦
    forall_congr' fun d ↦ forall_congr' fun hd ↦ forall_congr' fun _ ↦ forall_congr' fun b ↦ ?_
  rw [joins_iff log (sub hj),leaves_iff log (sub hd)]
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
