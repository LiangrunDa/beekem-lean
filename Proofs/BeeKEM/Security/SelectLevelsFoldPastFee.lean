module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPastRestrict

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Neighborhood (Coord)
open Online
open Subview (collect others children)
variable {a : Coord m q} {r : Slot q}

def peak (N R : Nat) := N.choose (min R (N/2))

theorem choose_peak {N R a : Nat} (low : a ≤ R) : N.choose a ≤ peak N R := by
  unfold peak
  rcases le_total (N/2) R with high|small
  · rw [min_eq_right high]
    exact Nat.choose_le_middle ..
  rw [min_eq_left small]
  induction low using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ d hd ih => exact (Nat.choose_le_succ_of_lt_half_left (hd.trans_le small)).trans ih

theorem peak_pow (q R : Nat) : peak (q-1) R ≤ (q+1)^R :=
  (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (min_le_left _ _)))

theorem peak_mono {N R D : Nat} (low : R ≤ D) : peak N R ≤ peak N D :=
  choose_peak ((min_le_left ..).trans low)

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem past_fee {N R : Nat} (total : Cuts.total hh k i t ≤ N)
    (size : (t.dag.past (i.val+1)).card ≤ R) : Cuts.price hh k i t ≤ peak N R :=
  (Native.Pricing.product _ _ _ _).trans ((Nat.choose_le_choose _ total).trans
    (choose_peak ((within_past run hit.2.2).trans size)))

theorem fee_bound {R : Nat} (full : Cuts.Full hh k i t)
    (size : (t.dag.past (i.val+1)).card ≤ R) : Cuts.price hh k i t ≤ peak (q-1) R :=
  past_fee run hit ((Cuts.total_le run hit full).trans (Density.touched_bound run hit)) size

theorem read_bound {R : Nat} (full : Cuts.Full hh k i t)
    (size : q ≤ R+1+t.log.countP readOnly) : Cuts.price hh k i t ≤ peak (q-1) R := by
  have count := requests run hit
  exact fee_bound run hit full ((past_le run hit.2.2).trans (by omega))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
