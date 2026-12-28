module

public import Proofs.BeeKEM.Security.SelectLevelsRecentChosen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

section Fixed

open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {x : Draw P m q h} {hh : 0 < h} {b u : User m} {τ : Tape P}
    {c j l : Nat} {i : Slot q} {p : P.PK}

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "M" => Lineage.plan q hh v (i.val+1)

variable (alloc : Allocated hh x v) (sent : v.ops (i.val+1) = .update u τ)
    (inj : Function.Injective (table x))

include log mem alloc sent

theorem current_of_subset (sub : chosen (M) ⊆ roster i t) :
    ∀ b, Ancestor.Current v.net v.ops v.seen (i.val+1) b := by
  intro b idx p path pk
  obtain ⟨_,issued,_⟩ := path.to_root v.closed v.honest mem sent
  let r := Archive.entry v.net idx
  have pos : coordinate q b r ∈ chosen (M) := by
    rw [← mark_leaf hh,address_personal]
    exact Lineage.marks ⟨_,path,rfl⟩
  obtain ⟨d,live,eq⟩ := mem_image.mp (sub pos)
  obtain ⟨s,used,atD⟩ := used_at log mem hh live
  rw [eq,address_personal] at atD
  obtain ⟨rfl,_⟩ := alloc.bound.injective hh (used_of_issued issued.1) used atD
  obtain ⟨key,leaf⟩ := (member_iff log mem).mp live
  have same := member_key log mem alloc leaf
  rw [eq,address_personal] at same
  exact leaf.trans (congrArg some (same.symm.trans (alloc.leaf _ _ _ issued.1 pk).symm))

include inj in
theorem current_iff : (∀ b, Ancestor.Current v.net v.ops v.seen (i.val+1) b) ↔
    chosen (M) = roster i t :=
  ⟨fun now ↦ Subset.antisymm (subset_of_current log mem alloc sent inj now)
    (roster_subset log mem alloc sent inj),fun eq ↦ current_of_subset log mem alloc sent eq.subset⟩

end Fixed

def extra (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  chosen (required hh i t) \ roster i t

open Wallet (necessary)
open Lineage (plan Review)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

local notation "M₀" => plan q hh V (i.val+1)
local notation "review" => Review V (i.val+1) (Transcript.log Y) k

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

theorem contains_members (up : IsUpdate (tr).log (i.val+1)) :
    roster i (tr) ⊆ chosen (required hh i (tr)) := by
  obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
  have log : Roster.Aligned V (tr).dag (tr).log := Roster.aligned_derived (D) k (x,y) w B f
  rw [required_eq hh K e f k i x y w B limit room inj up]
  exact roster_subset log mem (allocated_derived hh K e f k x y w B limit room) sent inj

theorem exact_count (up : IsUpdate (tr).log (i.val+1)) :
    count hh i (tr) + 1 = (members i (tr)).card + (extra hh i (tr)).card := by
  obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
  have log : Roster.Aligned V (tr).dag (tr).log := Roster.aligned_derived (D) k (x,y) w B f
  have alloc := allocated_derived hh K e f k x y w B limit room
  have sub := contains_members hh K e f k i x y w B limit room inj up
  have eq := card_sdiff_add_card_eq_card sub
  have pos : 0 < (required hh i (tr)).keep i := by rw [required_deep]; exact hh
  rw [extra,← roster_card log mem alloc.bound,add_comm (roster i (tr)).card,eq,chosen_card pos,
    count,required_eq hh K e f k i x y w B limit room inj up,
    Replay.Nearby.changes hh K e f k i x y w B limit room inj up]

theorem extra_empty_iff (up : IsUpdate (tr).log (i.val+1)) :
    extra hh i (tr) = ∅ ↔ ∀ b, Ancestor.Current (V).net (V).ops (V).seen (i.val+1) b := by
  obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
  have log : Roster.Aligned V (tr).dag (tr).log := Roster.aligned_derived (D) k (x,y) w B f
  have alloc := allocated_derived hh K e f k x y w B limit room
  rw [extra,sdiff_eq_empty_iff_subset,required_eq hh K e f k i x y w B limit room inj up,
    current_iff log mem alloc sent inj]
  exact ⟨fun sub ↦ Subset.antisymm sub (roster_subset log mem alloc sent inj),Eq.subset⟩

theorem regular_chosen (up : IsUpdate (tr).log (i.val+1)) (regular : Regular i (tr)) :
    chosen (required hh i (tr)) = roster i (tr) := by
  obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
  have alloc := allocated_derived hh K e f k x y w B limit room
  have log : Roster.Aligned V (tr).dag (tr).log := Roster.aligned_derived (D) k (x,y) w B f
  have start := Data.derived_creator D k (x,y) w B f ⟨_,mem⟩
  rw [required_eq hh K e f k i x y w B limit room inj up,← current_iff log mem alloc sent inj]
  exact ordered_current alloc inj log start mem sent regular.1 regular.2
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
