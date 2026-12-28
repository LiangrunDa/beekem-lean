module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberAgain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

def invitations (t : Transcript (User m)) (s : View) : View :=
  s.filter fun j ↦ (joins t j).isSome

def removals (t : Transcript (User m)) (s : View) : View :=
  s.filter fun j ↦ (leaves t j).isSome

theorem invited : j ∈ invitations t s ↔ j ∈ s ∧ ∃ b, joins t j = some b := by
  rw [invitations,mem_filter,Option.isSome_iff_exists]

theorem removed_at : j ∈ removals t s ↔ j ∈ s ∧ ∃ b, leaves t j = some b := by
  rw [removals,mem_filter,Option.isSome_iff_exists]

def targetOf (t : Transcript (User m)) (j : Nat) := (leaves t j).getD 0

def entry (t : Transcript (User m)) (j : Nat) :=
  Scan.lastAdd t.log (t.dag.past j) (targetOf t j)

def receiver (v : BeeKEM.Sample (User m) P) (t : Transcript (User m)) (d : Nat) :=
  if d = 0 then v.net.creator else (joins t d).getD 0

variable (log : Roster.Aligned v t.dag t.log)
include log

theorem visible_join (hj : j ∈ v.seen) (hd : d ∈ v.net.dag.past j)
    (join : (v.net.msg d).Adds b) :
    d ≤ Scan.lastAdd t.log (t.dag.past j) b := by
  have shown := (log.add_iff (v.closed _ hj hd)).mpr join
  exact le_sup (f := id) (Scan.mem_added.mpr ⟨by rw [← log.graph]; exact hd,shown⟩)

theorem entry_lt (hj : j ∈ v.seen) : entry t j < j :=
  (Scan.lastAdd_lt (log.positive j hj)).mpr fun _ past _ _ ↦ t.dag.ranked past

theorem entry_facts (hj : j ∈ v.seen) (del : leaves t j = some b) :
    receiver v t (entry t j) = b ∧
      (entry t j = 0 ∨ entry t j ∈ invitations t (t.dag.past j)) := by
  have live := (removal_info hj ((leaves_iff log hj).mpr del)).2
  have tag : targetOf t j = b := by simp [targetOf,del]
  by_cases zero : entry t j = 0
  · refine ⟨?_,.inl zero⟩
    rw [receiver,ite_eq_left zero]
    rcases membership (v.closed _ hj) live with yes|⟨d,hd,join⟩
    · exact yes.symm
    rw [entry,tag] at zero
    exact ((log.positive _ (v.closed j hj hd)).not_ge
      ((visible_join log hj hd join).trans_eq zero)).elim
  have positive : 0 < Scan.lastAdd t.log (t.dag.past j) b := by
    rw [← tag]
    exact Nat.pos_of_ne_zero zero
  have mem : entry t j ∈ Scan.added t.log (t.dag.past j) b := by
    rw [entry,tag]
    exact Turns.last_added positive
  obtain ⟨old,found⟩ := Scan.mem_added.mp mem
  have seen := v.closed j hj (show entry t j ∈ v.net.dag.past j by rw [log.graph]; exact old)
  have add := (joins_iff log seen).mp ((log.add_iff seen).mp found)
  exact ⟨by simp [receiver,zero,add],.inr (invited.mpr ⟨old,b,add⟩)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
