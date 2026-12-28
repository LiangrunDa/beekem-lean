module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsFault

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Timing (counter Checkpoint EntryLog Witness InOrder)
open TracePlan (required CheckedOld)
open Lineage (AllPCS)

variable {i j l : Slot q} {hh : 0 < h} {k r u : Nat} {t : Transcript (User m)}
    {b : User m} {s : View}

def blind (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (b : User m) (s : View) :=
  ¬ visible t s ∧ (required hh i t).initial b = true

def behind (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (b : User m) (s : View) :=
  visible t s ∧ counter t.log s b < atSlot t i b ∧
    (initial hh k i t b s ∨ ∃ j, held hh k i t b s j ∧ ¬ Timing.Asked t.log (j.val+1))

def rejoined (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (b : User m) (s : View) :=
  atSlot t i b + k ≤ counter t.log s b ∧ atSlot t i b < restart t s b ∧
    (¬ Timing.JoinsBefore t.dag t.log (i.val+1) s b) ∧ initial hh k i t b s

theorem zero_of_blind (none : ¬ visible t s) : counter t.log s b = 0 :=
  Nat.eq_zero_of_not_pos (fun pos ↦ none (Timing.counter_seen pos))

theorem split_fault (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (leak : Query.compromise b s ∈ t.log) :
    fault hh k i t b s ↔
      blind hh i t b s ∨ behind hh k i t b s ∨ rejoined hh k i t b s := by
  constructor
  · rintro (ini|⟨j,bad⟩)
    · by_cases yes : visible t s
      · rcases (checkpoint hit).gap run.log hit.1.1 leak yes with low | high
        · exact .inr (.inl ⟨yes,low,.inl ini⟩)
        have adv : atSlot t i b + k ≤ counter t.log s b := high
        have late := (advanced run.log hit pos leak).mpr adv
        have lt := Nat.lt_of_add_lt_add_right (adv.trans_lt ini.2)
        refine .inr (.inr ⟨high,lt,fun good ↦ ?_,ini⟩)
        have w := (Lineage.witness_iff hit.2.1).mpr late
        have le := w.leaf_count run.log.toActual hit.1.1 leak good
        rw [← Scan.later_eq] at le
        exact (initial_iff.mpr ini.2).not_ge le
      exact .inl ⟨yes,ini.1⟩
    obtain ⟨seen,low⟩ := held_early run hit leak bad
    exact .inr (.inl ⟨Timing.counter_seen seen,low,.inr ⟨j,bad,held_unasked run.log hit leak bad⟩⟩)
  rintro (⟨none,on⟩ | ⟨_,_,ini | ⟨j,bad,_⟩⟩ | ⟨_,_,_,ini⟩)
  · exact .inl ⟨on,by rw [zero_of_blind none]; omega⟩
  · exact .inl ini
  · exact .inr ⟨j,bad⟩
  exact .inl ini

theorem disjoint_fault (pos : 0 < k) :
    (blind hh i t b s → ¬ behind hh k i t b s ∧ ¬ rejoined hh k i t b s) ∧
    (behind hh k i t b s → ¬ rejoined hh k i t b s) := by
  constructor
  · rintro ⟨none,_⟩
    refine ⟨fun early ↦ none early.1,fun late ↦ ?_⟩
    have high := late.1
    rw [zero_of_blind none] at high
    omega
  exact fun early late ↦ early.2.1.not_ge ((Nat.le_add_right ..).trans late.1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
