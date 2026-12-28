module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanLast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Neighborhood (Coord)
open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {hh : 0 < h} {x : Draw P m q h} {b u : User m} {τ : Tape P}
    {c j l d e : Nat} {i : Slot q} {p r : P.PK} {a : Coord m q}

variable (alloc : Allocated hh x v) (inj : Function.Injective (table x))
include alloc inj

theorem into_row (hj : j ∈ v.seen) {z : Version P} (hz : z ∈ (v.net.msg j).versions)
    (via : Security.Route (broadcasts v.net v.seen) (table x (Lineage.leafAddress hh a)) z.pk) :
    a ∈ chosen (Lineage.plan q hh v j) := by
  obtain ⟨d,atD⟩ := List.mem_iff_getElem?.mp hz
  have dst : IssuedAt v.net v.ops v.seen z.pk (.layer j d) := ⟨hj,z,atD,rfl⟩
  obtain ⟨s,src,path⟩ := route_lift alloc inj via dst
  obtain ⟨address,place',key⟩ := alloc.lookup src
  exact (mark_leaf hh).mp (Lineage.marks ⟨s,path.trans (branch dst),inj key ▸ place'⟩)

end TracePlan

namespace Replay.RealLog

open TracePlan
open Neighborhood (Coord)

variable {hh : 0 < h} {i j : Slot q} {k : Nat} {t : Transcript (User m)} {a : Coord m q}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem row_update (on : Sum.inr j ∈ roster i t) : IsUpdate t.log (j.val+1) :=
  (row_recent.mp (run.roster_recent up on)).1

theorem extra_current {a : Coord m q} (on : a ∈ extra hh i t) :
    ∃ j, Sum.inr j ∈ roster i t ∧ (∃ y, Alert i t (j.val+1) y) ∧
      1 < (required hh i t).keep j ∧ a ∈ chosen (required hh j t) := by
  have updated (j : Slot q) (row : Sum.inr j ∈ roster i t) := run.row_update up row
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    have log := Roster.aligned_derived D k (x,y) w B f
    obtain ⟨chosen',miss⟩ := mem_sdiff.mp on
    rw [required_eq hh K e f k i x y w B limit room inj up] at chosen' ⊢
    obtain ⟨j,hj,row,alarm,z,hz,via,last⟩ := last_crossing log mem alloc inj sent chosen' miss
    let live := D.derivedFinal f B k w (x,y)
    have seen := live.net.dag.event_subset live.closed mem hj
    refine ⟨Repeated.slot q j,row,?_,reaches_two mem alloc inj sent seen hz last,?_⟩
    · rwa [alloc.bound.number seen]
    rw [required_eq hh K e f k _ x y w B limit room inj (updated _ row),alloc.bound.number seen]
    exact into_row alloc inj seen hz via

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
