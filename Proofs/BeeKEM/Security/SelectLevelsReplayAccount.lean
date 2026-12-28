module

public import Proofs.BeeKEM.Security.SelectLevelsReplayDirectory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

namespace Directory

variable {L W : Nat} (C : Directory m q h L W) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (k : Nat) (i : Slot q)

variable (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "tr" => Public.visible (Y)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem anchor_actual : (anchor (tr).log).value ≤ q+1 := by
  have a := HeaderLog.actual_values hh K e f k x y w B limit room
  exact anchor_le _ _ a.log a.allocated.bound

theorem account :
    (C.rejected hh k i (tr) → (C.groups hh k).omitted hh k i x (tr)) ∧
    ((C.groups hh k).omitted hh k i x (tr) →
      C.rejected hh k i (tr) ∨ C.Missing x ∧ C.found hh k (tr) ∧ Screen.Accept k i.val (tr)) := by
  have small := anchor_actual hh K e f k x y w B limit room
  have decide := C.found_iff hh k (tr) small
  simp only [Groups.omitted,groups]
  cases eq : (search hh k C.profile C.models (tr)).value with
  | none =>
    have no : ¬ C.found hh k (tr) := by simp [decide,eq]
    have iff := Profile.entire_admitted hh k K e f x y w B limit room
    exact ⟨fun h ↦ ⟨h.1,mt iff.mp h.2.2⟩,fun h ↦ .inl ⟨h.1,no,mt iff.mpr h.2⟩⟩
  | some j =>
    have yes := decide.mpr (by simp [eq])
    refine ⟨fun h ↦ (h.2.1 yes).elim,fun h ↦ .inr ⟨?_,yes,h.1⟩⟩
    rintro ⟨b,actual⟩
    have good := C.sound hh k (tr) small eq b
    rw [actual] at good
    exact h.2 good

end Directory

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
