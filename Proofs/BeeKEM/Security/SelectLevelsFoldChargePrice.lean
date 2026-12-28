module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeBill

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Timing (counter)
open Turns (atSlot want bans needs)
open TracePlan (required)
open LeafChoice (exposed)

variable {hh : 0 < h} {k l r e : Nat} {i j : Slot q} {t : Transcript (User m)}
    {b c : User m} {s v : View}

open Repair (units charge expense wrong key_iff sum_keys restrictTo extend no_sentinel)
open Online.Adaptive (Policy)

theorem charge_window (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (E : Finset (User m)) :
    charge E (want hh i t) (bans k t) ≤ E.card + i.val / (k+1) :=
  (charge_history run hit full E).trans (Nat.add_le_add_left
    (Nat.div_le_div_right ((history_le ..).trans (earlier_le run hit))) _)

theorem expense_window (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (F : Policy m q) :
    expense F hh k i t ≤ (wrong F hh k i t).card + i.val / (k+1) :=
  charge_window run hit full _

theorem minimum_window (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (F : Fin n → Policy m q) :
    Assignment.minimum F hh k i t ≤ (Assignment.unavoidable F hh k i t).card + i.val / (k+1) :=
  charge_window run hit full _

theorem price_history (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (pos : 0 < k) :
    price hh k i t ≤ (exposed t).card + (history (exposed t) i t).card / (k+1) := by
  rw [price_charge run hit,affected_eq run pos]
  exact charge_history run hit full _

theorem price_window (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) :
    price hh k i t ≤ (exposed t).card + i.val / (k+1) := by
  rw [price_charge run hit]
  exact (charge_window run hit full _).trans
    (Nat.add_le_add_right (card_le_card (affected_subset ..)) _)

theorem price_large (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (pos : 0 < k)
    (le : (history (exposed t) i t).card ≤ k) :
    price hh k i t = (exposed t).card := by
  have high := price_history run hit full pos
  rw [Nat.div_eq_of_lt (Nat.lt_succ_of_le le),Nat.add_zero] at high
  have low := price_ge hh k i t
  rw [affected_eq run pos] at low
  exact le_antisymm high low

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
