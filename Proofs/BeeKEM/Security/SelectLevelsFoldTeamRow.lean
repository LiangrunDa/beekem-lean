module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamClock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

namespace Personal

open Online.Adaptive.Ordinal (index index_eq target_le issued_le)
open Branching (fits)
open Family.Disclosure.Reads.ByRequest.Share.Paid (constant)

open TracePlan (members)

theorem roster_update {P : Suite} {v : BeeKEM.Sample (User m) P}
    (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (bound : Origin.Bounded q v) (live : b ∈ members i t)
    (row : TracePlan.address i t b = .inr j) : Query.update b (j.val+1) ∈ t.log := by
  obtain ⟨_,leaf⟩ := (TracePlan.member_iff log mem).mp live
  obtain ⟨idx,issued,_,eq⟩ := TracePlan.member_address log mem leaf
  have used := Origin.used_of_issued issued
  rw [eq] at row
  cases entry : Archive.entry v.net idx with
  | none => rw [entry] at row; contradiction
  | some a =>
    rw [entry] at used row
    obtain ⟨seen,rot⟩ := used
    have number := bound.number seen
    have same := Sum.inr.inj row
    change Repeated.slot q a = j at same
    rw [← same,number]
    rw [(v.honest _ seen).2] at rot
    apply Roster.update_log.mp
    apply (log.records a (bound a seen).1 _).mpr
    refine ⟨seen,?_⟩
    cases act : v.ops a <;> simp [act,Message.Rotates,Action.send,Roster.erase] at rot ⊢
    exact rot.symm

theorem row_sent (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (live : b ∈ members i t) (row : TracePlan.address i t b = .inr j) :
    Query.update b (j.val+1) ∈ t.log := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    exact roster_update (Roster.aligned_derived D k (x,y) w B f) mem alloc.bound live row

theorem row_initial {a : User m} (row : TracePlan.address i t b = .inl a) : b = a := by
  unfold TracePlan.address TracePlan.coordinate at row
  split at row
  · exact Sum.inl.inj row
  contradiction

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
