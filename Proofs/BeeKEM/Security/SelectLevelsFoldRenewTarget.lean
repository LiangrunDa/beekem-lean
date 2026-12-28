module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewEarlier

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Timing (counter Positive EntryLog)
open Turns (atSlot restart visible)

namespace Renewal

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k w : Nat}
    {s v : View} {b : User m} {e d : Nat}

open Origin

theorem before_invitation {y : BeeKEM.Sample (User m) P}
    (log : Roster.Aligned y t.dag t.log) (mem : i.val+1 ∈ y.seen)
    (on : Sum.inl b ∈ roster i t) (seen : e ∈ t.dag.atEvent (i.val+1))
    (rot : Query.update b e ∈ t.log) :
    e ≤ Scan.lastAdd t.log (t.dag.atEvent (i.val+1)) b := by
  obtain ⟨x,live,eq⟩ := mem_image.mp on
  obtain ⟨idx,p,cur,addr⟩ := current_address log mem live
  rw [addr] at eq
  cases src : Archive.entry y.net idx with
  | some c => rw [src,coordinate] at eq; contradiction
  | none =>
    rw [src,coordinate] at eq
    obtain rfl := Sum.inl.inj eq
    rw [← log.graph] at seen ⊢
    have sub := y.net.dag.event_subset y.closed mem
    have le := cur.latest e seen ((log.rotate_iff (sub seen)).mp rot)
    cases idx with
    | zero => omega
    | succ j =>
      obtain ⟨_,a,add⟩ := initial_add log (issued_subset _ _ sub cur.issued) src
      have early := (issued_succ_iff.mp cur.issued).1
      exact (Nat.le_of_succ_le_succ le).trans (le_sup (f := id)
        (Scan.mem_added.mpr ⟨early,a,add⟩))

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (on : Sum.inl b ∈ roster i t)
include run up on

theorem target_prefix :
    earlier t b (t.dag.atEvent (i.val+1)) =
      Security.rotations t.log (t.dag.atEvent (i.val+1)) b := by
  ext e
  rw [mem_earlier,mem_rotations]
  refine ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun ⟨mem,rot⟩ ↦ ⟨mem,rot,?_⟩⟩
  cases run with
  | mk K a f x y w B limit room inj =>
    let D := generate m q h hh K a
    obtain ⟨hi,_,_,_⟩ := Lineage.update hh K a f k x y w B i up
    exact before_invitation (Roster.aligned_derived D k (x,y) w B f) hi on mem rot

theorem target_restart :
    restart t (t.dag.atEvent (i.val+1)) b = atSlot t i b := by
  rw [← earlier_card,target_prefix run up on,atSlot,Timing.counter_eq]

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
