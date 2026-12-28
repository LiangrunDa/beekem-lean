module

public import Proofs.BeeKEM.Security.SelectLevelsLeafFits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

open TracePlan (chosen mem_chosen members roster address coordinate Regular Unseen)

open TracePlan (Cold CheckedOld regular_chosen unrotated_iff regular_full)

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

theorem paid (up : IsUpdate (tr).log (i.val+1)) (top : (E).optimal.keep i = h)
    (ok : Basic hh k R i (tr)) : price hh k i (tr) ≤ R := by
  have eq := regular_chosen hh K e f k i x y w B limit room inj up ok.1
  rcases ok.2 with low | size | some | few
  · exact low
  · have exactSize := TracePlan.exact_count hh K e f k i x y w B limit room inj up
    have empty : TracePlan.extra hh i (tr) = ∅ := sdiff_eq_empty_iff_subset.mpr eq.subset
    rw [empty,card_empty,add_zero] at exactSize
    exact (price_count hh top).trans (Nat.le_of_succ_le_succ (exactSize.le.trans size))
  · exact Nat.le_of_succ_le_succ ((price_roster hh eq).trans some)
  exact Nat.le_of_succ_le_succ ((price_rotations hh eq top).trans few)

theorem cold_missed (pos : 0 < k) (bad : Cold k i (tr)) : missed hh k R i (tr) := by
  have sub := TracePlan.contains_members hh K e f k i x y w B limit room inj bad.1.2.2
  have blocked := TracePlan.unrotated_of_unseen sub bad.2
  refine ⟨bad.1,TracePlan.uncovered blocked pos,.inl fun top ↦ ?_⟩
  exact blocked.blocks pos ((TracePlan.full_iff hh).mp top).2

theorem missed_cold (pos : 0 < k) (bad : missed hh k R i (tr)) (basic : Basic hh k R i (tr)) :
    Cold k i (tr) := by
  have hit := bad.1
  have same := regular_chosen hh K e f k i x y w B limit room inj hit.2.2 basic.1
  refine ⟨hit,(unrotated_iff same).mp (by_contra fun ok ↦ ?_)⟩
  have top := (regular_full hh K e f k i x y w B limit room inj hit pos basic.1).mpr ok
  exact (bad.2.2.resolve_left (not_not.mpr top)).not_ge
    (paid hh K e f k i x y w B limit room inj R hit.2.2 top basic)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
