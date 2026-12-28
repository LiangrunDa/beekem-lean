module

public import Proofs.BeeKEM.Security.SelectLevelsGrowAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

theorem anchor_bound {m q h : Nat} {hh : 0 < h} {t : Transcript (User m)}
    (run : Replay.RealLog q hh k t) : (Replay.anchor t.log).value ≤ q+1 := by
  cases run with
  | mk K e f x y w B limit room _ =>
    exact Replay.Directory.anchor_actual hh K e f k x y w B limit room

theorem denied_iff {m q h : Nat} {hh : 0 < h} {t : Transcript (User m)} (i : Slot q)
    (run : Replay.RealLog q hh k t) :
    Replay.Mixed.Denied q h k i t ↔ Participation.Denied hh k i t := by
  apply and_congr_right
  intro hit
  rw [← run.checked hit]
  exact ⟨ne_of_lt,fun ne ↦ lt_of_le_of_ne ((Evidence.byLog q h k t).optimal_le i) ne⟩

variable (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)

def overdueTest : Spot.Test m q :=
  ⟨fun z k ↦ Grow.audit (height q z) k (d z).2.2.1,
    _,Grow.audit_poly pm pq (poly_height pq),fun _ _ _ _ ↦ Grow.audit_steps _ _ _ _⟩

theorem overdue_iff : RealIff q (event (overdueTest pm pq d)) (overdue d) :=
  fun z k pos _ t run ↦ (Grow.audit_iff _ _ _ t (anchor_bound run)).trans
    ((denied_iff _ run).trans (denied_overdue d z k pos t run.log))

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
