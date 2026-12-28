module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedQuota

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Neighborhood (Coord)
open AncestorCheck (clash)
open Finset

variable {i j : Slot q} {t : Transcript (User m)} {x : User m} {s : View}

open Lineage (leafAddress)
open HeaderLog (Equality Faithful label)

variable {same : Equality m q h} {a : Coord m q}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (seed : Draw P m q h)
    {p : P.PK}

local notation "D" => generate m q h hh K e

variable (f : Transform (Draw P m q h) n) (k : Nat) (w : Nat → Bool)
    (y : Nat → Bits n) (A : Veil.Player (User m) P n) (i : Slot q)

local notation "tapeLog" => Game.run (Source.game (Data.derived D f)) A k w (seed,y)

variable (fill : P.SK) {b r : Nat}

local notation "withKeys" r => Game.run (Source.game (Data.derived D f))
  (player fill (i.val+1) k r A) k w (seed,y)

theorem cost_on_accept (lim : Game.QueryBound A (q+1))
    (hit : Screen.Accept k i.val (tapeLog)) :
    (trace (i.val+1) D f k (seed,y) w A).toFinset.card ≤ quota m i := by
  have ok := HeaderLog.equalities_faithful (table seed)
  rw [trace_card hh K e seed f k w y A i ok]
  exact bounded hh _ (Timing.entries_derived D k (seed,y) w A f) hit
    (lim.length _ _ _ _)

theorem unchanged_score (lim : Game.QueryBound A (q+1)) (le : quota m i ≤ b)
    (hit : Screen.Accept k i.val (withKeys b) ∨ Screen.Accept k i.val (tapeLog)) :
    (withKeys b) = (tapeLog) := by
  rcases hit with one | two
  · have enough := cost_on_accept hh K e seed f k w y _ i (query fill _ _ b lim) one
    exact (stable fill (i.val+1) D f k (seed,y) w A le_rfl (enough.trans le)).1
  exact (saturated fill (i.val+1) D f k (seed,y) w A
    ((cost_on_accept hh K e seed f k w y A i lim two).trans le)).1

theorem score_iff (lim : Game.QueryBound A (q+1)) (le : quota m i ≤ b) :
    Screen.Accept k i.val (withKeys b) ↔ Screen.Accept k i.val (tapeLog) := by
  constructor
  · intro hit
    rwa [unchanged_score hh K e seed f k w y A i fill lim le (.inl hit)] at hit
  intro hit
  rwa [unchanged_score hh K e seed f k w y A i fill lim le (.inr hit)]

theorem over_iff (ok : Faithful same (table seed)) (le : b ≤ r) :
    b < width hh same k i (withKeys r) ↔ b < width hh same k i (tapeLog) := by
  rw [← trace_card hh K e seed f k w y _ i ok,← trace_card hh K e seed f k w y _ i ok,
    ← not_le,← not_le,fit_iff fill (i.val+1) D f k (seed,y) w A le]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
