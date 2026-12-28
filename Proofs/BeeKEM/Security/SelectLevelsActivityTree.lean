module

public import Proofs.BeeKEM.Security.SelectLevelsActivityDyadic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Activity

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Ranked (adds)
open LeafChoice (blocked)
open Participation (authors silent)
open TracePlan (required)

variable {i j : Slot q} {hh : 0 < h} {k r : Nat} {t : Transcript (User m)}

open Intervals (fee minimum)
open Replay.Ranked (amount)

theorem tree (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    TracePlan.count hh i t ≤ Replay.Ranked.capacity t (i.val+1) ∧
    TracePlan.volume hh i t ≤ amount (adds t (i.val+1) + 1) := by
  refine ⟨(TracePlan.count_active hh i t).trans ?_,?_⟩ <;> cases run with
  | mk K e f x y w B budget room inj =>
    have bound := Replay.Ranked.bounds hh K e f k i x y w B budget room inj hit
    have eq := TracePlan.required_eq hh K e f k i x y w B budget room inj hit.2.2
    first
    | rw [eq]; exact bound.1
    | unfold TracePlan.volume; rw [eq]; exact bound.2.1

theorem minimum_adds (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    minimum hh i t ≤ 2^(4*adds t (i.val+1)+3) := by
  obtain ⟨s,v⟩ := tree run hit
  have cap := (Replay.Ranked.leaves_bounds (adds t (i.val+1))).2
  unfold Replay.Ranked.capacity at s
  unfold amount at v
  unfold minimum
  refine (Nat.mul_le_mul_left _ v).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fee_adds (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    fee hh k i t ≤ 2^(4*adds t (i.val+1)+3+(blocked k t).card+(earlier i t).card) := by
  refine (fee_dyadic hh k i t).trans ((Nat.mul_le_mul_right _ (minimum_adds run hit)).trans_eq ?_)
  rw [← pow_add,← add_assoc]

theorem fee_history (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (once : TracePlan.SingleEntry t) :
    fee hh k i t ≤ 2^(4*(adds t (i.val+1)+1)+2*(earlier i t).card+(silent i t).card) := by
  have cut := blocked_count run.log hit pos once
  exact (fee_adds run hit).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Activity
