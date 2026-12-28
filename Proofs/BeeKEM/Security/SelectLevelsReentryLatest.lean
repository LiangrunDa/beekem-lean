module

public import Proofs.BeeKEM.Security.SelectLevelsReentryCurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {i j : Slot q} {b : User m}
    (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)

include log mem

theorem current_address (live : b ∈ members i t) :
    ∃ idx p, CurrentIndex v.net (v.net.dag.atEvent (i.val+1)) b p idx ∧
      address i t b = coordinate q b (Archive.entry v.net idx) := by
  obtain ⟨p,leaf⟩ := (member_iff log mem).mp live
  obtain ⟨idx,issued,key,label⟩ := (stamped_tied log mem).label leaf
  have sub := v.net.dag.event_subset v.closed mem
  have latest : Roster.Latest v.net (v.net.dag.atEvent (i.val+1)) (stamped i t) := by
    simpa only [stamped,← log.graph] using log.replay_latest (i.val+1) sub
  refine ⟨idx,p,⟨issued,key,latest _ _ label⟩,?_⟩
  rw [address,label,Option.getD_some,log.entry_eq issued sub]

theorem roster_row_recent (bound : Bounded q v) (on : Sum.inr j ∈ roster i t) :
    Sum.inr j ∈ recent i t := by
  obtain ⟨b,live,eq⟩ := mem_image.mp on
  obtain ⟨idx,p,cur,addr⟩ := current_address log mem live
  have used := used_of_issued (issued_subset _ _ (v.net.dag.event_subset v.closed mem) cur.issued)
  rw [addr] at eq
  cases src : Archive.entry v.net idx with
  | none => rw [src,coordinate] at eq; contradiction
  | some c =>
    rw [src,coordinate] at eq
    rw [src] at used
    obtain rfl := Sum.inr.inj eq
    rw [row_recent,bound.number used.1]
    exact ⟨⟨b,(log.rotate_iff used.1).mpr used.2⟩,fun _ up ↦ log.publicLog.last mem cur src up⟩

end TracePlan

namespace Replay.RealLog

open TracePlan

variable {hh : 0 < h} {i j : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem roster_recent (on : Sum.inr j ∈ roster i t) : Sum.inr j ∈ recent i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    exact roster_row_recent (Roster.aligned_derived D k (x,y) w B f) mem alloc.bound on

theorem stale_extra : (stale hh i t).toRight ⊆ (extra hh i t).toRight := by
  intro j hj
  obtain ⟨_,on,old⟩ := mem_stale.mp (mem_toRight.mp hj)
  exact mem_toRight.mpr (mem_sdiff.mpr ⟨mem_chosen.mpr on,
    fun live ↦ old (run.roster_recent up live)⟩)

theorem ordered_rows (order : Ordered i t) : (stale hh i t).toRight = ∅ := by
  have sub := run.stale_extra up
  rw [run.ordered_extra up order] at sub
  exact eq_empty_of_forall_notMem fun _ mem ↦ notMem_empty _ (mem_toRight.mp (sub mem))

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
