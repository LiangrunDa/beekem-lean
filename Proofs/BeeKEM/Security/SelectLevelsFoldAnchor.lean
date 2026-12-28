module

public import Proofs.BeeKEM.Security.SelectLevelsFoldGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Ordinal

open Turns (atSlot)

variable {b : User m} {r : Transcript (User m)} {c : Nat}

open TracePlan (stale Ordered roster)
open LeafChoice (blocked)

def seed (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) : Guess m q where
  initial x := decide (x ∈ Cuts.initial hh i t)
  turn x := index q (atSlot t i x)

def differences (i : Slot q) (r t : Transcript (User m)) :=
  univ.filter fun x ↦ atSlot r i x ≠ atSlot t i x

def mistakes (A B C : Finset (User m)) := (B \ A) ∪ (A ∩ C)

def loss (hh : 0 < h) (k : Nat) (i : Slot q) (r t : Transcript (User m)) :=
  (mistakes (Cuts.initial hh i r) (Cuts.initial hh i t) (blocked k t)).card +
    (stale hh i t).toRight.card + 2*(differences i r t).card

def costAt (k : Nat) (i : Slot q) (r t : Transcript (User m)) :=
  (mistakes (roster i r).toLeft (roster i t).toLeft (blocked k t)).card +
    2*(differences i r t).card

theorem mistakes_eq :
    (seed hh i r).chart.initialErrors hh k i t =
      mistakes (Cuts.initial hh i r) (Cuts.initial hh i t) (blocked k t) := by
  ext x
  simp only [Chart.initialErrors,Guess.chart,seed,mem_union,mem_filter,decide_eq_false_iff_not,
    decide_eq_true_eq,mistakes,mem_sdiff,mem_inter,and_comm]

theorem differences_eq (run : Replay.RealLog q hh k r) (hit : Screen.Accept k i.val r) :
    (seed hh i r).wrong i t = differences i r t := by
  ext x
  rw [Guess.wrong,differences,mem_filter,mem_filter]
  simp only [seed,index_eq (target_le run hit x)]

theorem budget_seed (run : Replay.RealLog q hh k r) (hit : Screen.Accept k i.val r) :
    (seed hh i r).budget hh k i t = loss hh k i r t := by
  rw [Guess.budget,mistakes_eq,differences_eq run hit,loss]

theorem ordered_loss (run : Replay.RealLog q hh k r) (hit : Screen.Accept k i.val r)
    (ord : Ordered i r) (now : Replay.RealLog q hh k t) (ok : Screen.Accept k i.val t)
    (order : Ordered i t) : loss hh k i r t = costAt k i r t := by
  rw [loss,Cuts.initial,Cuts.initial,run.ordered_roster hit.2.2 ord,
    now.ordered_roster ok.2.2 order,now.ordered_rows ok.2.2 order,card_empty,Nat.add_zero,costAt]

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
