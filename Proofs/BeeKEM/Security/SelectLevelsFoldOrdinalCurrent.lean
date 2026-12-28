module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalGuess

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

open TracePlan (stale Ordered InitialClear roster)

namespace Guess

variable (D : Guess m q) (k : Nat) (i : Slot q) (t : Transcript (User m))

def initialWrong :=
  ((roster i t).toLeft.filter fun x ↦ D.initial x = false) ∪
  ((LeafChoice.blocked k t).filter fun x ↦ D.initial x = true)

def current := (D.initialWrong k i t).card + 2*(D.wrong i t).card

def Exact : Prop :=
  (∀ x ∈ (roster i t).toLeft, D.initial x = true) ∧
  (∀ x ∈ LeafChoice.blocked k t, D.initial x = false) ∧
  ∀ x, (D.turn x).val = atSlot t i x

theorem exact_iff : D.Exact k i t ↔ D.current k i t = 0 := by
  simp only [Exact,current,Nat.add_eq_zero_iff,Nat.mul_eq_zero,OfNat.ofNat_ne_zero,false_or,
    card_eq_zero,initialWrong,mem_union,not_or,forall_and,wrong,eq_empty_iff_forall_notMem,mem_filter,
    not_and,Bool.not_eq_false,Bool.not_eq_true,mem_univ,true_implies,ne_eq,not_not,and_assoc]

theorem clear (ok : D.Exact k i t) : InitialClear k i t := by
  apply disjoint_left.mpr
  exact fun x yes no ↦ Bool.noConfusion ((ok.1 x yes).symm.trans (ok.2.1 x no))

variable {k i t} (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (order : Ordered i t)
include run hit order

theorem budget_current : D.budget hh k i t = D.current k i t := by
  rw [budget,run.ordered_rows hit.2.2 order,card_empty,Nat.add_zero,Chart.initialErrors,
    Cuts.initial,run.ordered_roster hit.2.2 order]
  rfl

theorem current_le : D.chart.policy.misses hh k i t ≤ D.current k i t :=
  (D.misses_le hh k i t run hit).trans_eq (D.budget_current run hit order)

theorem perfect (ok : D.Exact k i t) :
    Cuts.Full hh k i t ∧ D.chart.policy.misses hh k i t = 0 :=
  ⟨(run.ordered_full hit order).mpr (D.clear k i t ok),
    Nat.eq_zero_of_le_zero ((D.current_le run hit order).trans_eq ((D.exact_iff k i t).mp ok))⟩

end Guess

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
