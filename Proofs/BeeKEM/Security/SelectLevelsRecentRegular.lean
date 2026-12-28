module

public import Proofs.BeeKEM.Security.SelectLevelsRecentBatches

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {r k R : Nat}
    {a : Coord m q} {hh : 0 < h}

def Regular (i : Slot q) (t : Transcript (User m)) := SingleEntry t ∧ Ordered i t

def Unrotated (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ b s, Query.compromise b s ∈ t.log ∧ (required hh i t).initial b = true ∧
    ¬ ∃ o ∈ s, IsUpdate t.log o

theorem no_later {s : View} (none : ¬ ∃ o ∈ s, IsUpdate t.log o) (b : User m) (r : Nat) :
    Scan.later t.log s b r = 0 := by
  rw [Scan.later,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro j mem
  obtain ⟨seen,_,up⟩ := mem_filter.mp mem
  exact none ⟨j,seen,b,Scan.mem_updates.mp up⟩

theorem Unrotated.blocks (bad : Unrotated hh i t) (pos : 0 < k) :
    ¬ (required hh i t).leaves.OutsideWallet t.log k := by
  obtain ⟨b,s,leak,on,none⟩ := bad
  intro free
  have le := (free b s leak).1 on
  rw [no_later none] at le
  exact pos.not_ge le

theorem outside_iff_rotated (log : Timing.EntryLog t.dag t.log)
    (hit : Screen.Accept k i.val t) (pos : 0 < k) (once : SingleEntry t)
    (empty : stale hh i t = ∅) :
    (required hh i t).leaves.OutsideWallet t.log k ↔ ¬ Unrotated hh i t := by
  refine ⟨fun free bad ↦ bad.blocks pos free,fun good ↦ ?_⟩
  apply (checked_old_iff log.toActual hit).mp
  intro b s leak
  rw [empty]
  refine ⟨?_,fun _ mem ↦ (notMem_empty _ mem).elim⟩
  rintro (mem|⟨on,no⟩)
  · exact (notMem_empty _ mem).elim
  have order := ((once b).joined_first log).in_order (log.positive b s leak)
  exact (good ⟨b,s,leak,on,fun seen ↦ no ⟨seen,order.before _ _⟩⟩).elim

section Actual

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

theorem stale_eq_empty (up : IsUpdate (tr).log (i.val+1)) (regular : Regular i (tr)) :
    stale hh i (tr) = ∅ := by
  obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
  have alloc := allocated_derived hh K e f k x y w B limit room
  have log : Roster.Aligned V (tr).dag (tr).log := Roster.aligned_derived (D) k (x,y) w B f
  have start := Data.derived_creator D k (x,y) w B f ⟨_,mem⟩
  have now := ordered_current alloc inj log start mem sent regular.1 regular.2
  rw [stale_empty up,required_eq hh K e f k i x y w B limit room inj up]
  exact current_recent alloc log mem sent inj now
    (Timing.entries_derived D k (x,y) w B f) regular.1

theorem regular_count (up : IsUpdate (tr).log (i.val+1)) (regular : Regular i (tr)) :
    count hh i (tr) ≤ m := by
  have le := count_le hh up
  rw [stale_eq_empty hh K e f k i x y w B limit room inj up regular,card_empty,add_zero] at le
  exact le

theorem regular_full (hit : Screen.Accept k i.val (tr)) (pos : 0 < k)
    (regular : Regular i (tr)) :
    (E).optimal.keep i = h ↔ ¬ Unrotated hh i (tr) := by
  rw [full_iff hh,and_iff_right (feasible_of_update hh K e f k i x y w B limit room inj hit.2.2)]
  exact outside_iff_rotated (Timing.entries_derived D k (x,y) w B f) hit pos regular.1
    (stale_eq_empty hh K e f k i x y w B limit room inj hit.2.2 regular)

end Actual
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
