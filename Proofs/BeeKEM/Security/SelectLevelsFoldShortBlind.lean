module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortVisible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Common.Pack (Labeling)
open Neighborhood (Coord)

def blind (b : User m) (i : Slot q) (t : Transcript (User m)) :=
  Sum.inl b ∈ roster i t ∧ ∃ s, Query.compromise b s ∈ t.log ∧ ¬ Turns.visible t s

theorem initial_exposure : Sum.inl b ∈ Exposure.revealed q k t ↔
    ∃ s, Query.compromise b s ∈ t.log ∧
      Scan.later t.log s b (Scan.lastAdd t.log s b) < k := by
  rw [Exposure.revealed_iff,← Bool.not_eq_true,Labeling.permitted_initial]
  push Not
  rfl

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem row_safe {r : Slot q} (on : Sum.inr r ∈ roster i t) :
    Sum.inr r ∉ Exposure.revealed q k t := by
  rw [Exposure.revealed_iff,← Bool.not_eq_true,not_not,Labeling.permitted_row]
  intro x s leak seen up
  exact enough_row run.log.toActual hit leak (run.roster_recent hit.2.2 on) seen up

theorem budget_peers (low : q < 5 + t.log.countP readOnly) : SeesPeers i t := by
  have bound := requests run hit
  exact peer_short run hit.2.2 (by omega)

theorem blind_iff (pos : 0 < k) (low : q < 5 + t.log.countP readOnly) (a : Coord m q) :
    a ∈ chosen (required hh i t) ∧ a ∈ Exposure.revealed q k t ↔
      ∃ b, a = .inl b ∧ blind b i t := by
  rw [run.peer_roster hit.2.2 (budget_peers run hit low)]
  cases a with
  | inr j =>
    exact ⟨fun ⟨on,held⟩ ↦ (row_safe run hit on held).elim,
      fun ⟨_,impossible,_⟩ ↦ by contradiction⟩
  | inl b =>
    rw [initial_exposure]
    constructor
    · rintro ⟨on,s,leak,late⟩
      exact ⟨b,rfl,on,s,leak,fun lit ↦ low.not_ge
        (discrepancy run hit leak ((Renewal.split run hit on leak lit).mp late))⟩
    rintro ⟨a,eq,on,s,leak,dark⟩
    cases eq
    have zero : Timing.counter t.log s b = 0 := Turns.zero_of_blind dark
    have cnt := Turns.restart_add t s b
    exact ⟨on,s,leak,by omega⟩

theorem blind_size (yes : blind b i t) :
    2 ≤ (people i t).card ∧ 1 ≤ m ∧ 1 ≤ i.val ∧ 4 ≤ q := by
  have sub : ({Sum.inl b,Sum.inr i} : Finset (Coord m q)) ⊆ roster i t :=
    insert_subset yes.1 (singleton_subset_iff.mpr (Subview.self_roster run hit.2.2))
  have size : 2 ≤ (members i t).card := by
    simpa using (card_le_card sub).trans
      (card_image_le (f := TracePlan.address i t) (s := members i t))
  have low := size.trans (card_le_card (run.members_people hit.2.2))
  have high := people_bound run hit.2.2
  have ids := members_le i t
  obtain ⟨_,s,leak,_⟩ := yes
  have ask := with_snapshot run hit leak
  exact ⟨low,by omega,by omega,by omega⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
