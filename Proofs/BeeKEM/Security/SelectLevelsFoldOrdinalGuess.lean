module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalDiff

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

structure Guess (m q : Nat) where
  initial : User m → Bool
  turn : User m → Fin (q+2)

namespace Guess

variable (D : Guess m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))

def chart : Chart m q where
  initial := D.initial
  mark b u := decide (u = D.turn b)

def wrong := univ.filter fun b ↦ (D.turn b).val ≠ atSlot t i b

theorem diff_subset (b : User m) :
    D.chart.diff i t b ⊆ {D.turn b,index q (atSlot t i b)} := by
  intro u mem
  have ne := (mem_filter.mp mem).2.2
  by_contra no
  simp only [mem_insert,mem_singleton,not_or] at no
  simp [chart,no.1,no.2] at ne

theorem diff_empty (good : b ∉ D.wrong i t) : D.chart.diff i t b = ∅ := by
  have eq : (D.turn b).val = atSlot t i b := by simpa [wrong] using good
  have same : D.turn b = index q (atSlot t i b) := by
    rw [Fin.ext_iff,← eq,index_eq (Nat.le_of_lt_succ (D.turn b).isLt)]
  apply eq_empty_of_forall_notMem
  intro u mem
  exact (mem_filter.mp mem).2.2 (by simp only [chart,same])

theorem delta_le : D.chart.delta i t ≤ 2*(D.wrong i t).card := by
  have eq : D.chart.delta i t = ∑ b ∈ D.wrong i t, (D.chart.diff i t b).card := by
    apply (sum_subset (subset_univ _) _).symm
    intro b _ good
    rw [D.diff_empty i t good,card_empty]
  rw [eq,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun b _ ↦ (card_le_card (D.diff_subset i t b)).trans
    ((card_insert_le _ _).trans (by rw [card_singleton]))

def budget := (D.chart.initialErrors hh k i t).card + (stale hh i t).toRight.card +
    2*(D.wrong i t).card

theorem bound_le : D.chart.bound hh k i t ≤ D.budget hh k i t :=
  Nat.add_le_add_left (D.delta_le i t) _

theorem misses_le (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    D.chart.policy.misses hh k i t ≤ D.budget hh k i t :=
  (D.chart.misses_le run hit).trans (D.bound_le hh k i t)

end Guess

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
