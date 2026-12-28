module

public import Proofs.BeeKEM.Security.SelectLevelsTraceLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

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

theorem observed_iff {M : Profile m q} {l : Nat} :
    (Evidence.byLog q h l (tr)).Valid M ↔
      M.Sources x (V) ∧ M.leaves.OutsideWallet (tr).log l := by
  rw [Evidence.byLog_eq inj]
  obtain ⟨_,one,values⟩ := (HeaderLog.equalities_faithful (table x)).read
  exact Evidence.valid_iff (t := (tr)) (HeaderLog.actual hh K e f k x y w B limit room one values)

theorem zero_valid (up : IsUpdate (tr).log (i.val+1)) :
    (Evidence.byLog q h 0 (tr)).Valid (M₀) := by
  obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
  have alloc := allocated_derived hh K e f k x y w B limit room
  exact (observed_iff hh K e f k x y w B limit room inj).mpr
    ⟨Lineage.sources alloc mem sent,Profile.outside_zero _ _⟩

theorem feasible_of_update (up : IsUpdate (tr).log (i.val+1)) : Feasible h i (tr) := by
  apply full_of_valid (zero_valid hh K e f k i x y w B limit room inj up)
  have top := Lineage.top q hh (V) (i.val+1)
  rw [slot_number] at top
  exact top.ge

theorem required_eq (up : IsUpdate (tr).log (i.val+1)) :
    required hh i (tr) = M₀ := by
  apply Contains.eq
  · obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    have ready := feasible_of_update hh K e f k i x y w B limit room inj up
    have src := ((observed_iff hh K e f k x y w B limit room inj).mp
      (required_valid hh ready)).1
    have full : h ≤ (required hh i (tr)).keep (Repeated.slot q (i.val+1)) := by
      rw [slot_number,required_deep]
    exact Lineage.least alloc mem sent src (.of_injective inj) full
  apply least_required hh (zero_valid hh K e f k i x y w B limit room inj up)
  have top := Lineage.top q hh (V) (i.val+1)
  rw [slot_number] at top
  exact top.ge

theorem outside_iff_review (hit : Screen.Accept k i.val (tr)) :
    (required hh i (tr)).leaves.OutsideWallet (tr).log k ↔ review := by
  rw [← Replay.Nearby.full_iff_review hh K e f k i x y w B limit room inj hit,
    full_iff hh, and_iff_right (feasible_of_update hh K e f k i x y w B limit room inj hit.2.2)]
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
