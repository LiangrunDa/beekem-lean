module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityAdds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

open Nearby (active)

def amount (R : Nat) := 2^(2*R)

def Crowded (q h k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ (Evidence.byLog q h k t).optimal.keep i = h ∧
    ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    R < min (q-1) (capacity t (i.val+1)) ∧
    (R < (Wallet.necessary i t).card ∨ R < adds t (i.val+1) + 1)

theorem Crowded.large {i : Slot q} {k R : Nat} {t : Transcript (User m)}
    (many : Crowded q h k R i t) :
    R < i.val+1 ∧ R < q-1 ∧ R+2 ≤ 2*(adds t (i.val+1) + 1) := by
  have le := many.2.2.2.1
  have cap := (leaves_bounds (adds t (i.val+1))).2
  unfold capacity at le
  omega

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

local notation "J" => Finset.toRight (touched i (Transcript.log (tr)))
local notation "c" => Fin.val i + 1

theorem bounds (hit : Screen.Accept k i.val (tr)) :
    (active i (M₀)).card ≤ capacity (tr) (c) ∧
    Lineage.volume (J) (M₀) ≤ amount (adds (tr) (c) + 1) ∧
    adds (tr) (c) + 1 ≤ capacity (tr) (c) ∧ capacity (tr) (c) ≤ q-1 := by
  have log : Roster.Aligned V (tr).dag (tr).log := Roster.aligned_derived (D) k (x,y) w B f
  obtain ⟨mem,u,τ,sent⟩ := Lineage.update hh K e f k x y w B i hit.2.2
  have alloc := allocated_derived hh K e f k x y w B limit room
  have total := Accounting.derived _ k (x,y) w _ f limit mem
  obtain ⟨a,b,ask⟩ := hit.2.1
  have read := Accounting.one ask
  change 1 ≤ (Transcript.log Y).countP Accounting.readOnly at read
  have depth := actual_capacity log mem
  have high := (leaves_bounds (adds (tr) (c))).2
  have leaf := Lineage.active_capacity alloc inj mem sent
  rw [slot_number] at leaf
  have off : Repeated.slot q (c) ∉ (J) := by
    rw [slot_number]
    exact fun seen ↦ (lt_irrefl i) (before (t := tr) (mem_toRight.mp seen))
  refine ⟨le_min (Nearby.active_le hh K e f k i x y w B limit room inj hit.2.2)
    (by omega),?_,(capacity_bounds log mem).1,?_⟩
  · exact (Lineage.volume_capacity alloc inj mem sent off).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans (depth.trans high)))
  unfold capacity
  omega

variable {R : Nat}

theorem crowded_of_pending
    (lost : pending (origin m q h) k R (amount R) i (tr))
    (good : ¬ Mixed.Denied q h k i (tr)) : Crowded q h k R i (tr) := by
  obtain ⟨hit,passed,many,hide⟩ :=
    ((pending_iff hh K e f k i x y w B limit room inj R (amount R)).mp lost).resolve_left good
  obtain ⟨act,vol,add,short⟩ := bounds hh K e f k i x y w B limit room inj hit
  refine ⟨hit,(Nearby.full_iff_review hh K e f k i x y w B limit room inj hit).mpr passed,
    hide,?_⟩
  rw [min_eq_right short]
  rcases many with big|big
  · exact ⟨big.trans_le act,.inl (big.trans_le (card_le_card
      (Nearby.inside_roster hh K e f k i x y w B limit room inj hit.2.2)))⟩
  have over : R < adds (tr) (c) + 1 := lt_of_not_ge fun le ↦
    big.not_ge (vol.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 le)))
  exact ⟨over.trans_le add,.inr over⟩

theorem pending_small (small : Screen.Accept k i.val (tr) → capacity (tr) (c) ≤ R) :
    pending (origin m q h) k R (amount R) i (tr) ↔ Mixed.Denied q h k i (tr) := by
  refine ⟨fun lost ↦ Classical.byContradiction fun good ↦ ?_,fun bad ↦
    (pending_iff hh K e f k i x y w B limit room inj R (amount R)).mpr (.inl bad)⟩
  have over := crowded_of_pending hh K e f k i x y w B limit room inj lost good
  exact over.2.2.2.1.not_ge ((min_le_right ..).trans (small lost.1))

end Actual

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
