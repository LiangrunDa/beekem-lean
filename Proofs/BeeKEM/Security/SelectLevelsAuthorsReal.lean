module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsSilent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

inductive RealLog (q : Nat) (hh : 0 < h) (k : Nat) : Transcript (User m) → Prop where
  | mk {P : Suite} {n : Nat} (K : Keys P) (e : P.SK ↪ Bits n)
      (f : Transform (Draw P m q h) n) (x : Draw P m q h)
      (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)
      (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
      (inj : Function.Injective (table x)) :
      RealLog q hh k (Public.visible
        (Game.run (Source.game (Data.derived (generate m q h hh K e) f)) B k w (x,y)))

namespace RealLog

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t)

include run

theorem log : Timing.EntryLog t.dag t.log := by
  cases run with
  | mk K e f x y w B _ _ _ => exact Timing.entries_derived (generate m q h hh K e) k (x,y) w B f

variable (hit : Screen.Accept k i.val t)
include hit

theorem ready : TracePlan.Feasible h i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    exact TracePlan.feasible_of_update hh K e f k i x y w B limit room inj hit.2.2

theorem checked :
    (Evidence.byLog q h k t).optimal.keep i = h ↔ TracePlan.CheckedOld hh k i t := by
  rw [TracePlan.full_iff hh,and_iff_right (run.ready hit),
    TracePlan.checked_old_iff run.log.toActual hit]

variable (reg : TracePlan.Regular i t)
include reg

theorem no_stale : TracePlan.stale hh i t = ∅ := by
  cases run with
  | mk K e f x y w B limit room inj =>
    exact TracePlan.stale_eq_empty hh K e f k i x y w B limit room inj hit.2.2 reg

theorem current : TracePlan.chosen (TracePlan.required hh i t) = TracePlan.roster i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    exact TracePlan.regular_chosen hh K e f k i x y w B limit room inj hit.2.2 reg

theorem full (pos : 0 < k) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔ ¬ TracePlan.Unseen i t := by
  rw [TracePlan.full_iff hh,and_iff_right (run.ready hit),
    TracePlan.outside_iff_rotated run.log hit pos reg.1 (run.no_stale hit reg),
    TracePlan.unrotated_iff (run.current hit reg)]

end RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
