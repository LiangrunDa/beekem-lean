module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampWitness

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Neighborhood (Coord)
open Origin

variable {i : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}

theorem flagged_candidates (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (bound : Bounded q v) : flagged i t ⊆ candidates i t := by
  intro a ha
  obtain ⟨miss,j,b,hit,rfl⟩ := mem_flagged.mp ha
  refine mem_candidates.mpr ⟨miss,b,fun ok ↦ sees_member_alert.mp ok j hit,?_⟩
  obtain ⟨hj,u,_,_,active,_⟩ := hit
  rw [← log.graph] at hj
  have sub := v.net.dag.event_subset v.closed mem
  obtain ⟨p,leaf⟩ := (log.active_iff (sub hj)).mp active
  obtain ⟨idx,cur,tag⟩ := log.current_index (sub hj) leaf
  have used := used_of_issued (issued_subset _ _ (v.closed _ (sub hj)) cur.issued)
  simp only [atSend,tag,Option.getD_some]
  cases entry : Archive.entry v.net idx with
  | none => exact .inl rfl
  | some l =>
    rw [entry] at used
    have issued := cur.issued
    rw [Archive.entry_some entry] at issued
    have past := (issued_succ_iff.mp issued).1
    refine .inr ⟨Repeated.slot q l,rfl,?_⟩
    rw [bound.number used.1,← log.graph]
    exact ⟨v.net.dag.event_closed _ _ hj past,(log.rotate_iff used.1).mpr used.2⟩

end TracePlan

namespace Replay.RealLog

open TracePlan

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))

include run up

theorem extra_link {a : Neighborhood.Coord m q} (ha : a ∈ extra hh i t) :
    ∃ j, 1 < (required hh i t).keep j ∧ Link i t j a := by
  obtain ⟨on,miss⟩ := mem_sdiff.mp ha
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    have log := Roster.aligned_derived D k (x,y) w B f
    rw [required_eq hh K e f k i x y w B limit room inj up] at on ⊢
    exact link_of_chosen log mem alloc inj sent on miss

theorem flag_bounds : extra hh i t ⊆ flagged i t ∧ flagged i t ⊆ candidates i t := by
  constructor
  · intro a ha
    obtain ⟨_,_,link⟩ := run.extra_link up ha
    exact link.flagged (mem_sdiff.mp ha).2
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    exact flagged_candidates (Roster.aligned_derived D k (x,y) w B f) mem alloc.bound

theorem count_flagged :
    TracePlan.count hh i t + 1 ≤ (members i t).card + (flagged i t).card := by
  rw [run.count_extra up]
  exact Nat.add_le_add_left (card_le_card (run.flag_bounds up).1) _

theorem count_alerts :
    TracePlan.count hh i t + 1 ≤ (members i t).card + (alerts i t).card :=
  (run.count_flagged up).trans (Nat.add_le_add_left flagged_le _)

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
