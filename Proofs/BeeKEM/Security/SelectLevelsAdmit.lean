module

public import Proofs.BeeKEM.Security.SelectLevelsCertify

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Profile

variable (hh : 0 < h) (M : Profile m q) (k : Nat) (t : Transcript (User m))
    (same : HeaderLog.Equality m q h)

def Admitted : Prop :=
  (Evidence.observe 0 t same).Valid M ∧
    HeaderLog.returns hh (HeaderLog.label same) M.leaves t.log k = true

theorem outside_zero : M.leaves.OutsideWallet t.log 0 :=
  fun _ _ _ ↦ ⟨fun _ ↦ Nat.zero_le _,fun _ _ _ _ ↦ Nat.zero_le _⟩

variable (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "T" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "snaps" => Archive.snapshots (D) k (x,y) w (Data.adapt D f k x w B)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem updates :
    (Evidence.observe 0 (T) (HeaderLog.equalities (table x))).Valid M ↔
      Gate.Passed (check M (table x)) V := by
  obtain ⟨_,inj,eq⟩ := (HeaderLog.equalities_faithful (table x)).read
  have sim := HeaderLog.actual hh K e f k x y w B limit room inj eq
  exact (Evidence.gate_iff (M := M) (k := 0) (t := (T)) sim).trans
    (and_iff_left (outside_zero M _))

theorem wallet :
    HeaderLog.returns hh (HeaderLog.label (HeaderLog.equalities (table x))) M.leaves
      (T).log k = true ↔ Screen.Listed (known (book M.leaves x)) (snaps) := by
  obtain ⟨_,inj,eq⟩ := (HeaderLog.equalities_faithful (table x)).read
  have sim := HeaderLog.actual hh K e f k x y w B limit room inj eq
  exact sim.wallet.trans (Scan.walletFor_iff_listed hh K e f k x y w B limit _)

theorem admitted_iff :
    M.Admitted hh k (Public.visible (T)) (HeaderLog.equalities (table x)) ↔
    Gate.Passed (check M (table x)) V ∧ Screen.Listed (known (book M.leaves x)) (snaps) :=
  and_congr (updates hh M k K e f x y w B limit room) (wallet hh M k K e f x y w B limit room)

theorem admitted_iff_valid (agree : M.leaves.UniformValues (table x)) :
    M.Admitted hh k (Public.visible (T)) (HeaderLog.equalities (table x)) ↔
      (Evidence.observe k (Public.visible (T)) (HeaderLog.equalities (table x))).Valid M := by
  have checked := Evidence.actual_valid (M := M) hh K e f k x y w B limit room
    (HeaderLog.equalities_faithful (table x))
  rw [admitted_iff hh M k K e f x y w B limit room,
    passed_iff (allocated_derived hh K e f k x y w B limit room),
    ← Scan.walletFor_iff_listed hh K e f k x y w B limit, agree.walletFor_iff]
  exact checked.symm

end Profile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
