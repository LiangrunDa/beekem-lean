module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThinSplit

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

def visibleExtra (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  Sum.inl b ∈ roster i t ∧ ∃ s, Query.compromise b s ∈ t.log ∧ Turns.visible t s ∧
    ¬ thin i t s ∧ ¬ Renewal.Anchored t b s ∧ Renewal.Excess k i t b s

def snapshots (i : Slot q) (t : Transcript (User m)) :=
  ∀ b, Sum.inl b ∈ roster i t → ∀ s, Query.compromise b s ∈ t.log → Turns.visible t s →
    thin i t s ∨ Renewal.Anchored t b s

theorem snapshots.excludes (ok : snapshots i t) : ¬ visibleExtra k i t b := by
  rintro ⟨live,s,leak,lit,wide,none,_⟩
  exact none ((ok b live s leak lit).resolve_left wide)

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (few : thin i t (t.dag.atEvent (i.val+1)))
include run hit pos few

theorem local_iff (c : Coord m q) :
    c ∈ chosen (required hh i t) ∧ c ∈ Exposure.revealed q k t ↔
      ∃ b, c = .inl b ∧ (blind b i t ∨ visibleExtra k i t b) := by
  rw [run.peer_roster hit.2.2 (thin_peers run hit.2.2 few)]
  cases c with
  | inr j =>
    exact ⟨fun ⟨on,held⟩ ↦ (row_safe run hit on held).elim,
      fun ⟨_,impossible,_⟩ ↦ by contradiction⟩
  | inl b =>
    rw [initial_exposure]
    constructor
    · rintro ⟨on,s,leak,low⟩
      refine ⟨b,rfl,?_⟩
      by_cases lit : Turns.visible t s
      · exact .inr ⟨on,s,leak,lit,(visible_need run hit few on leak lit).mp low⟩
      exact .inl ⟨on,s,leak,lit⟩
    rintro ⟨_,eq,bad⟩
    cases eq
    rcases bad with ⟨on,s,leak,dark⟩|⟨on,s,leak,lit,extra⟩
    · have zero : Timing.counter t.log s b = 0 := Turns.zero_of_blind dark
      have cnt := Turns.restart_add t s b
      exact ⟨on,s,leak,by omega⟩
    exact ⟨on,s,leak,(visible_need run hit few on leak lit).mpr extra⟩

theorem local_full (ok : snapshots i t) : Cuts.Full hh k i t ↔ ¬ Unseen i t := by
  rw [Cuts.Full,run.peer_full hit (thin_peers run hit.2.2 few),← not_iff_not,
    Renewal.initial_iff run pos hit,not_not]
  refine or_iff_left ?_
  rintro ⟨b,on,s,leak,lit,absent,bad⟩
  have small := (ok b on s leak lit).resolve_right absent
  exact no_excess run hit leak small (bad.resolve_left (no_lag run hit few))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
