module

public import Proofs.BeeKEM.Security.SelectLevelsRecentFresh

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

variable (alloc : Allocated hh x v) (log : Roster.Aligned v t.dag t.log)
    (mem : i.val+1 ∈ v.seen) (sent : v.ops (i.val+1) = .update u τ)

local notation "M" => Lineage.plan q hh v (i.val+1)

include alloc log mem sent

theorem row_issued {d : Slot q} (on : (M).leaves.row d = true) :
    IsUpdate t.log (d.val+1) := by
  obtain ⟨s,path,addr⟩ := Lineage.marked_zero alloc mem sent
    (i := d) (of_decide_eq_true on)
  obtain ⟨_,issued,_⟩ := path.to_root v.closed v.honest mem sent
  cases s with
  | person b idx =>
    have used := used_of_issued issued.1
    simp only [place] at addr
    cases eq : Archive.entry v.net idx with
    | none => simp [eq,personal,init,focus] at addr
    | some c =>
      rw [eq] at addr used
      obtain rfl := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj addr)))).1
      rw [alloc.bound.number used.1]
      exact ⟨b,(log.rotate_iff used.1).mpr used.2⟩
  | spare =>
    rw [place] at addr
    split at addr <;> simp [spare,focus] at addr
  | layer =>
    obtain ⟨_,_,_,lt,_⟩ := issued.2.issuer v.honest issued.1
    have zero := Lineage.altitude_of_place addr
    simp only [Lineage.altitude,focus,Security.Slot.height] at zero
    omega

variable (inj : Function.Injective (table x))
    (current : ∀ b, Ancestor.Current v.net v.ops v.seen (i.val+1) b)
include inj current

theorem current_row_recent {d : Slot q} (on : (M).leaves.row d = true) :
    Sum.inr d ∈ recent i t := by
  refine row_recent.mpr ⟨row_issued alloc log mem sent on,fun b up ↦ ?_⟩
  have seen := (update_of_log log (Nat.succ_pos _) up).1
  have used : Archive.Used v b (some (d.val+1)) := ⟨seen,(log.rotate_iff seen).mp up⟩
  have edge := (Lineage.issuer_iff alloc mem sent used).mp
    (by rw [Mask.issuer,slot_number]; exact on)
  obtain ⟨idx,p,cur,addr⟩ := Lineage.current_index mem sent (current b)
    (Lineage.unique alloc mem inj) edge
  exact log.publicLog.last mem cur addr up

theorem current_init_recent (actual : Timing.EntryLog t.dag t.log)
    (once : Timing.Once t.log b) (on : (M).initial b = true) :
    Sum.inl b ∈ recent i t := by
  have edge := (Lineage.issuer_iff (b := b) (r := none) alloc mem sent trivial).mp on
  have aligned : Roster.Aligned v v.net.dag t.log := by rw [log.graph]; exact log
  have first := enrolled log actual once (v.net.dag.event_subset v.closed mem)
  rw [initial_recent,← log.graph]
  exact Lineage.current_initial aligned mem sent (current b)
    (Lineage.unique alloc mem inj) first edge

theorem current_recent (actual : Timing.EntryLog t.dag t.log)
    (once : SingleEntry t) (a : Coord m q) (on : value (M).leaves a = true) :
    a ∈ recent i t := by
  cases a with
  | inl b => exact current_init_recent alloc log mem sent inj current actual (once b) on
  | inr d => exact current_row_recent alloc log mem sent inj current on
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
