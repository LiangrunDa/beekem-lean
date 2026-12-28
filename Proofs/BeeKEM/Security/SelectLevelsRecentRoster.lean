module

public import Proofs.BeeKEM.Security.SelectLevelsRecentLift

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

def stamped (i : Slot q) (t : Transcript (User m)) :=
  Roster.replay t.dag t.log (i.val+1) (t.dag.atEvent (i.val+1))

def members (i : Slot q) (t : Transcript (User m)) :=
  univ.filter fun b ↦ (stamped i t b).isSome = true

def coordinate (q : Nat) (b : User m) : Option Nat → Coord m q
  | none => .inl b
  | some j => .inr (Repeated.slot q j)

def address (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  coordinate q b (Roster.entry t.log ((stamped i t b).getD 0))

def roster (i : Slot q) (t : Transcript (User m)) :=
  (members i t).image (address i t)

theorem address_personal (q : Nat) (hh : 0 < h) (b : User m) (r : Option Nat) :
    Lineage.leafAddress hh (coordinate q b r) = personal q hh b r := by
  cases r <;> rfl

theorem members_le (i : Slot q) (t : Transcript (User m)) : (members i t).card ≤ m+1 := by
  simpa only [card_univ,User,Fintype.card_fin] using
    (card_le_card (subset_univ (members i t)))

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "M" => Lineage.plan q hh v (i.val+1)

include log mem

theorem stamped_tied : Roster.Tied v.net (view) (stamped i t) (tree) := by
  simpa only [stamped,← log.graph] using log.replay_tied mem (v.net.dag.event_subset v.closed mem)

theorem member_iff : b ∈ members i t ↔ (tree).Member b := by
  rw [members,mem_filter,and_iff_right (mem_univ _),Option.isSome_iff_ne_none,
    ne_eq,(stamped_tied log mem).none_iff]
  exact Option.ne_none_iff_exists'

theorem member_address (leaf : (tree).key b = some p) :
    ∃ j ∈ v.net.issued v.seen b, v.net.personal b j = some p ∧
      address i t b = coordinate q b (Archive.entry v.net j) := by
  obtain ⟨j,issued,key,stamp⟩ := (stamped_tied log mem).label leaf
  have sub := v.net.dag.event_subset v.closed mem
  refine ⟨j,issued_subset _ _ sub issued,key,?_⟩
  rw [address,stamp,Option.getD_some,log.entry_eq issued sub]

theorem used_at (hh : 0 < h) (live : b ∈ members i t) :
    ∃ r, Archive.Used v b r ∧ Lineage.leafAddress hh (address i t b) = personal q hh b r := by
  obtain ⟨_,leaf⟩ := (member_iff log mem).mp live
  obtain ⟨j,issued,_,eq⟩ := member_address log mem leaf
  exact ⟨_,used_of_issued issued,by rw [eq,address_personal]⟩

theorem address_inj (bound : Bounded q v) :
    Set.InjOn (address i t) (members i t) := by
  intro b hb d hd same
  obtain ⟨_,used,one⟩ := used_at log mem Nat.one_pos hb
  obtain ⟨_,other,two⟩ := used_at log mem Nat.one_pos hd
  rw [same,two] at one
  exact (bound.injective Nat.one_pos used other one.symm).1

theorem roster_card (bound : Bounded q v) :
    (roster i t).card = (members i t).card :=
  card_image_of_injOn (address_inj log mem bound)
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
