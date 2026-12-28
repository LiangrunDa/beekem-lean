module

public import Proofs.BeeKEM.Security.SelectLevelsOmitted
public import Proofs.BeeKEM.Security.LotteryCostRetryWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Profile

def rowsOf (h : Nat) (M : Mask m q) : Profile m q :=
  ⟨M.initial, fun j ↦ if M.row j then h else 0⟩

theorem leaves_rowsOf (hh : 0 < h) (M : Mask m q) : (rowsOf h M).leaves = M := by
  unfold leaves rowsOf
  congr
  funext j
  cases hj : M.row j <;> simp [hj, hh]

theorem mark_rowsOf (M : Mask m q) (a : Address m q h) : (rowsOf h M).mark a = M.mark a := by
  rcases a with _ | _ | ⟨i,l⟩
  · rfl
  · rfl
  cases hi : M.row i <;> simp [mark, Mask.mark, rowsOf, hi, l.isLt]

theorem rowsOf_sources {M : Mask m q} {v : BeeKEM.Sample (User m) P}
    {x : Draw P m q h} (ok : M.Sources x v) : (rowsOf h M).Sources x v := by
  intro op mem a τ up tree j lt active p hp
  have on : M.row (Repeated.slot q op) = true := by
    by_contra off
    simp [rowsOf,off] at active
  obtain ⟨dst,earlier,marked,same⟩ := ok op mem a τ up on j lt p hp
  exact ⟨dst,earlier,(mark_rowsOf M dst).trans marked,same⟩

def entire (m q : Nat) : Mask m q := ⟨fun _ ↦ true,fun _ ↦ true⟩

theorem entire_uniform (tab : Table P m q h) : (entire m q).UniformValues tab := by
  have yes (a : Address m q h) : (entire m q).mark a = true := by
    rcases a with _ | _ | _ <;> rfl
  exact fun a b _ ↦ (yes a).trans (yes b).symm

theorem entire_rostered (t : Transcript (User m)) : (entire m q).Rostered t.dag t.log :=
  fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (hh : 0 < h) (k : Nat) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "T" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem rowsOf_admitted (M : Mask m q) (on : M.Rostered (T).dag (T).log)
    (free : M.OutsideWallet (T).log k) :
    (rowsOf h M).Admitted hh k (Public.visible (T)) (HeaderLog.equalities (table x)) := by
  rw [admitted_iff hh _ k K e f x y w B limit room]
  have good := rowsOf_sources (sources_of_roster M hh K e f k x y w B limit room on)
  refine ⟨good.passed (allocated_derived hh K e f k x y w B limit room), ?_⟩
  rw [leaves_rowsOf hh]
  exact listed_of_wallet _ hh K e f k x y w B limit free

theorem entire_admitted :
    (rowsOf h (entire m q)).Admitted hh k (Public.visible (T)) (HeaderLog.equalities (table x)) ↔
      (entire m q).OutsideWallet (T).log k := by
  refine ⟨fun hit ↦ ?_,rowsOf_admitted hh k K e f x y w B limit room _ (entire_rostered (T))⟩
  have agree : (rowsOf h (entire m q)).leaves.UniformValues (table x) := by
    rw [leaves_rowsOf hh]
    exact entire_uniform _
  have good := (admitted_iff_valid hh _ k K e f x y w B limit room agree).mp hit
  have free := ((Evidence.actual_valid hh K e f k x y w B limit room
    (HeaderLog.equalities_faithful (table x))).mp good).2
  rwa [leaves_rowsOf hh] at free

end Profile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
