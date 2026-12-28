module

public import Mathlib.Data.Finset.Sum

public import Proofs.BeeKEM.Security.SelectLevelsMixedTouched

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord)
open Finset

theorem same_eq {tab : Table P m q h} (inj : Function.Injective tab) :
    Evidence.separate m q h = HeaderLog.equalities tab := by
  funext a b
  exact Bool.eq_iff_iff.mpr (by simp [Evidence.separate,HeaderLog.equalities,inj.eq_iff])

open Cover (touched)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

variable {M : Profile m q} {r : Seed m q h}

theorem copy_sources (target : M.keep i = h)
    (agree : Agrees (touched i (tr).log) M r) (good : M.Sources x (V)) :
    (encode i r).Sources x (V) := by
  intro op mem u τ sent tree l lt active p hp
  let j := Repeated.slot q op
  have sim := HeaderLog.actual_values hh K e f k x y w B limit room
  have up : Query.update u (j.val+1) ∈ (tr).log := by
    rw [show j.val+1 = op from sim.allocated.bound.number mem]
    exact Roster.update_log.mp ((sim.log.records op (sim.allocated.bound op mem).1 _).mpr
      ⟨mem,by rw [sent]; rfl⟩)
  obtain ⟨le,eq⟩ := agree.update target (Nat.zero_lt_of_lt active) up
  obtain ⟨a,early,marked,pk⟩ := good op mem u τ sent l lt (active.trans_le eq.le) p hp
  have all := sources_of_roster (rosterLeast (tr).dag (tr).log j) hh K e f k x y w B limit room
    (rosterLeast_rostered _ _ _)
  obtain ⟨b,_,on,same⟩ := all op mem u τ sent (rosterLeast_active ..) l lt p hp
  have eqab := inj (same.trans pk.symm)
  subst b
  exact ⟨a,early,agree.protect le early on marked,pk⟩

theorem checked : M.Admitted hh k (tr) (Evidence.separate m q h) ↔
    M.Sources x (V) ∧ M.leaves.OutsideWallet (tr).log k := by
  rw [same_eq inj,Profile.admitted_iff_valid hh M k K e f x y w B limit room (.of_injective inj)]
  exact Evidence.actual_valid hh K e f k x y w B limit room (HeaderLog.equalities_faithful (table x))

theorem copy_ok (target : M.keep i = h)
    (agree : Agrees (touched i (tr).log) M r) (ok : (E).Valid M) :
    (encode i r).Admitted hh k (tr) (Evidence.separate m q h) := by
  rw [Evidence.byLog_eq inj] at ok
  obtain ⟨source,wallet⟩ := (Evidence.actual_valid hh K e f k x y w B limit room
    (HeaderLog.equalities_faithful (table x))).mp ok
  exact (checked hh K e f k x y w B limit room inj).mpr
    ⟨copy_sources hh K e f k i x y w B limit room inj target agree source,agree.wallet target wallet⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed
