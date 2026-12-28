module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampBounds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

def number : Coord m q → Nat
  | .inl _ => 0
  | .inr j => j.val+1

def owner (t : Transcript (User m)) : Coord m q → Option (User m)
  | .inl x => some x
  | .inr j => (Roster.eventAt t.log (j.val+1)).map Roster.Event.author

def jump (t : Transcript (User m)) (a : Coord m q) (x : User m) : Coord m q :=
  atSend q t (number a,x)

theorem number_le (a : Coord m q) : number a ≤ q+1 := by
  cases a with
  | inl => exact Nat.zero_le _
  | inr j => exact Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)

theorem atSend_info (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (bound : Origin.Bounded q v) {e : Nat} (hit : Alert i t e x) :
    number (atSend q t (e,x)) < e ∧ owner t (atSend q t (e,x)) = some x := by
  obtain ⟨hj,_,_,_,active,_⟩ := hit
  rw [← log.graph] at hj
  have sub := v.net.dag.event_subset v.closed mem
  obtain ⟨p,leaf⟩ := (log.active_iff (sub hj)).mp active
  obtain ⟨idx,cur,tag⟩ := log.current_index (sub hj) leaf
  have used := Origin.used_of_issued (issued_subset _ _ (v.closed _ (sub hj)) cur.issued)
  simp only [atSend,tag,Option.getD_some]
  cases entry : Archive.entry v.net idx with
  | none => exact ⟨log.positive _ (sub hj),rfl⟩
  | some l =>
    rw [entry] at used
    have issued := cur.issued
    rw [Archive.entry_some entry] at issued
    have past := (issued_succ_iff.mp issued).1
    simp only [coordinate,number,owner,bound.number used.1]
    refine ⟨v.net.dag.ranked past,?_⟩
    have rot := used.2
    rw [(v.honest _ used.1).2] at rot
    rw [log.event used.1]
    cases op : v.ops l <;> simp [op,Message.Rotates,Action.send] at rot
    rw [rot]
    rfl

theorem info (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    {e : Nat} (hit : Alert i t e x) :
    number (atSend q t (e,x)) < e ∧ owner t (atSend q t (e,x)) = some x := by
  cases run with
  | mk K g f w y z B limit room inj =>
    let D := generate m q h hh K g
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K g f k w y z B i up
    have alloc := allocated_derived hh K g f k w y z B limit room
    exact atSend_info (Roster.aligned_derived D k (w,y) z B f) mem alloc.bound hit

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
