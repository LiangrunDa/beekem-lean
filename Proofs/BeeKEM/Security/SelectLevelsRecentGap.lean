module

public import Proofs.BeeKEM.Security.SelectLevelsRecentExact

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

open Replay.Nearby (Near origin pending)

def Unseen (i : Slot q) (t : Transcript (User m)) :=
  ∃ b s, Query.compromise b s ∈ t.log ∧ Sum.inl b ∈ roster i t ∧
    ¬ ∃ o ∈ s, IsUpdate t.log o

def Gap (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    (¬ CheckedOld hh k i t ∨ R+1 < (members i t).card + (extra hh i t).card)

def Basic (i : Slot q) (t : Transcript (User m)) (R : Nat) :=
  SingleEntry t ∧ Ordered i t ∧ (members i t).card ≤ R+1

def Cold (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ Unseen i t

def Visible (t : Transcript (User m)) :=
  ∀ b s, Query.compromise b s ∈ t.log → ∃ o ∈ s, IsUpdate t.log o

theorem Visible.not_unseen (all : Visible t) (i : Slot q) : ¬ Unseen i t := by
  rintro ⟨b,s,leak,_,none⟩
  exact none (all b s leak)

theorem unrotated_of_unseen (sub : roster i t ⊆ chosen (required hh i t))
    (bad : Unseen i t) : Unrotated hh i t := by
  obtain ⟨b,s,leak,live,none⟩ := bad
  exact ⟨b,s,leak,mem_chosen.mp (sub live),none⟩

theorem unrotated_iff (eq : chosen (required hh i t) = roster i t) :
    Unrotated hh i t ↔ Unseen i t := by
  refine ⟨?_,unrotated_of_unseen eq.symm.subset⟩
  rintro ⟨b,s,leak,on,none⟩
  exact ⟨b,s,leak,eq.subset (mem_chosen.mpr on),none⟩

theorem uncovered (bad : Unrotated hh i t) (pos : 0 < k) :
    ¬ (Profile.entire m q).OutsideWallet t.log k :=
  fun all ↦ bad.blocks pos (all.down (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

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

variable (R : Nat)

theorem active_size (up : IsUpdate (tr).log (i.val+1)) :
    (active i (M₀)).card + 1 = (members i (tr)).card + (extra hh i (tr)).card := by
  have eq := exact_count hh K e f k i x y w B limit room inj up
  rw [count,required_eq hh K e f k i x y w B limit room inj up,
    Replay.Nearby.changes hh K e f k i x y w B limit room inj up] at eq
  exact eq

theorem near_members (hit : Screen.Accept k i.val (tr)) :
    Near (origin m q h) k R i (tr) ↔ CheckedOld hh k i (tr) ∧
      (members i (tr)).card + (extra hh i (tr)).card ≤ R+1 := by
  have log : Timing.EntryLog (tr).dag (tr).log := Timing.entries_derived D k (x,y) w B f
  rw [Replay.Nearby.origin_iff hh K e f k i x y w B limit room inj R hit,
    checked_old_iff log.toActual hit,outside_iff_review hh K e f k i x y w B limit room inj hit,
    ← active_size hh K e f k i x y w B limit room inj hit.2.2,Nat.add_le_add_iff_right]

theorem gap_iff : pending (origin m q h) k R i (tr) ↔ Gap hh k R i (tr) := by
  unfold pending Gap
  refine and_congr_right fun hit ↦ ?_
  rw [near_members hh K e f k i x y w B limit room inj R hit,not_and_or,not_le,and_comm]

theorem cold_gap (pos : 0 < k) (bad : Cold k i (tr)) : Gap hh k R i (tr) := by
  have sub := contains_members hh K e f k i x y w B limit room inj bad.1.2.2
  have blocked := unrotated_of_unseen sub bad.2
  have log : Timing.EntryLog (tr).dag (tr).log := Timing.entries_derived D k (x,y) w B f
  exact ⟨bad.1,uncovered blocked pos,.inl
    (fun ok ↦ blocked.blocks pos ((checked_old_iff log.toActual bad.1).mp ok))⟩

theorem gap_cold (pos : 0 < k) (bad : Gap hh k R i (tr)) (basic : Basic i (tr) R) :
    Cold k i (tr) := by
  have hit := bad.1
  have regular : Regular i (tr) := ⟨basic.1,basic.2.1⟩
  have same := regular_chosen hh K e f k i x y w B limit room inj hit.2.2 regular
  have empty : extra hh i (tr) = ∅ := sdiff_eq_empty_iff_subset.mpr same.subset
  have le : (members i (tr)).card + (extra hh i (tr)).card ≤ R+1 := by
    rw [empty,card_empty,add_zero]
    exact basic.2.2
  have no := bad.2.2.resolve_right le.not_gt
  have log : Timing.EntryLog (tr).dag (tr).log := Timing.entries_derived D k (x,y) w B f
  refine ⟨hit,(unrotated_iff same).mp (by_contra fun yes ↦ no ?_)⟩
  exact (checked_old_iff log.toActual hit).mpr
    ((outside_iff_rotated log hit pos basic.1
      (stale_eq_empty hh K e f k i x y w B limit room inj hit.2.2 regular)).mpr yes)

end Actual
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
