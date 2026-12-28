module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberChanges

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

def capacity (d : Nat) :=
  if d ≤ 1 then d else Subview.allowance d d (d + (d+1)*d)

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem count_of_width {w r : Nat} (width : (people i t).card ≤ w+1)
    (few : (Subview.omissions i t).card ≤ r) :
    (Cuts.initial hh i t).card + (Cuts.old hh i t).card ≤ Subview.allowance w w r := by
  apply Nat.le_of_succ_le_succ
  rw [Nat.succ_eq_add_one,Cuts.coords_card,
    ← card_erase_add_one (mem_toRight.mp (LeafChoice.self_row hh i t))]
  exact Nat.succ_le_succ ((card_le_card (Subview.cover run up)).trans
    (Subview.gathered_bound run up (Subview.width_of_people run up width) few))

theorem coords_of_adds (small : adds i t ≤ d) :
    (Cuts.initial hh i t).card + (Cuts.old hh i t).card ≤ capacity d := by
  have width := (people_adds i t).trans (Nat.succ_le_succ small)
  unfold capacity
  split
  · rename_i tiny
    have vis := run.sees_pair up (width.trans (Nat.succ_le_succ tiny))
    exact Nat.le_of_succ_le_succ ((Cuts.peer_coords run up vis).trans
      ((card_le_card (run.members_people up)).trans width))
  exact count_of_width run up width (omission_bound run up small)

omit up in
theorem price_of_adds (hit : Screen.Accept k i.val t) (full : Cuts.Full hh k i t)
    (small : adds i t ≤ d) : Cuts.price hh k i t ≤ peak (q-1) (capacity d) :=
  (Native.Pricing.product _ _ _ _).trans ((Nat.choose_le_choose _
    ((Cuts.total_le run hit full).trans (Density.touched_bound run hit))).trans
      (choose_peak (coords_of_adds run hit.2.2 small)))

omit up in
theorem price_power (hit : Screen.Accept k i.val t) (full : Cuts.Full hh k i t)
    (small : adds i t ≤ d) : Cuts.price hh k i t ≤ (q+1)^capacity d :=
  (price_of_adds run hit full small).trans (peak_pow ..)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
