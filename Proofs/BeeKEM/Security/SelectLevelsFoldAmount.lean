module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSize

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

open Size (weight)

def units (X : Finset (Coord m q)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  weight X.toLeft.card (blocked k t).card +
    weight (X.toRight.erase i).card (held k i t).card

def amount (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  units (chosen (required hh i t)) k i t

theorem amount_eq :
    amount hh k i t =
      weight (initial hh i t).card (blocked k t).card + weight (old hh i t).card (held k i t).card :=
  rfl

theorem limits :
    2^amount hh k i t ≤ price hh k i t ∧ price hh k i t ≤ 2^(4*amount hh k i t) := by
  have left := Size.weigh (initial hh i t).card (blocked k t).card
  have right := Size.weigh (old hh i t).card (held k i t).card
  rw [amount_eq,pow_add,Nat.mul_add,pow_add]
  exact ⟨Nat.mul_le_mul left.1 right.1,Nat.mul_le_mul left.2 right.2⟩

theorem log_lower (cost : price hh k i t ≤ L) : amount hh k i t ≤ Nat.log 2 L :=
  Nat.le_log_of_pow_le (by decide) (limits.1.trans cost)

theorem log_upper (pos : 0 < L) (low : amount hh k i t ≤ Nat.log 2 L) :
    price hh k i t ≤ L^4 := by
  refine limits.2.trans ?_
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) low).trans
    (Nat.pow_log_le_self _ pos.ne')) _

theorem ordered_amount (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (order : Ordered i t) : amount hh k i t = units (roster i t) k i t := by
  rw [amount,run.ordered_roster hit.2.2 order]

theorem ordered_price (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (order : Ordered i t) :
    price hh k i t =
      Separator.fee (roster i t).toLeft (blocked k t) *
        Separator.fee ((roster i t).toRight.erase i) (held k i t) := by
  rw [price,firstCost,rowCost,initial,old,run.ordered_roster hit.2.2 order]

theorem log_roster (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (order : Ordered i t) (clear : InitialClear k i t)
    (pos : 0 < L) (low : units (roster i t) k i t ≤ Nat.log 2 L) :
    Full hh k i t ∧ price hh k i t ≤ L^4 :=
  ⟨(run.ordered_full hit order).mpr clear,log_upper pos ((ordered_amount run hit order).trans_le low)⟩

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
