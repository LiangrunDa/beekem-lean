module

public import Proofs.BeeKEM.Security.SelectLevelsReentryLatest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open LeafChoice (blocked)
open Common.Pack (Labeling)

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)} {b : User m}

def InitialClear (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Disjoint (roster i t).toLeft (blocked k t)

def ExtraClear (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ b s, Query.compromise b s ∈ t.log →
    (Sum.inl b ∈ extra hh i t → k ≤ Scan.later t.log s b (Scan.lastAdd t.log s b)) ∧
    ∀ j, Sum.inr j ∈ extra hh i t → j.val+1 ∈ s → Query.update b (j.val+1) ∈ t.log →
      k ≤ Scan.issuedAfter t.log s b (j.val+1)

theorem not_blocked : b ∉ blocked k t ↔
    ∀ s, Query.compromise b s ∈ t.log → k ≤ Scan.later t.log s b (Scan.lastAdd t.log s b) := by
  rw [LeafChoice.blocked,mem_filter,and_iff_right (mem_univ _),Bool.not_eq_false]
  exact Labeling.permitted_initial

theorem initial_clear_iff : InitialClear k i t ↔
    ∀ b, Sum.inl b ∈ roster i t → ∀ s, Query.compromise b s ∈ t.log →
      k ≤ Scan.later t.log s b (Scan.lastAdd t.log s b) := by
  simp only [InitialClear,disjoint_left,mem_toLeft,not_blocked]

theorem extra_clear_empty (no : extra hh i t = ∅) : ExtraClear hh k i t := by
  intro b s _
  rw [no]
  exact ⟨fun mem ↦ (notMem_empty _ mem).elim,fun _ mem ↦ (notMem_empty _ mem).elim⟩

end TracePlan

namespace Replay.RealLog

open TracePlan

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem full_roster : (Evidence.byLog q h k t).optimal.keep i = h ↔
    InitialClear k i t ∧ ExtraClear hh k i t := by
  rw [full_iff hh,and_iff_right (run.ready hit),initial_clear_iff]
  constructor
  · intro free
    refine ⟨fun b live s leak ↦ (free b s leak).1
      (mem_chosen.mp (run.roster_required hit.2.2 live)),?_⟩
    intro b s leak
    obtain ⟨ini,row⟩ := free b s leak
    exact ⟨fun on ↦ ini (mem_chosen.mp (mem_sdiff.mp on).1),
      fun j on ↦ row j (mem_chosen.mp (mem_sdiff.mp on).1)⟩
  rintro ⟨initial,rest⟩ b s leak
  obtain ⟨ini,row⟩ := rest b s leak
  constructor
  · intro on
    by_cases live : Sum.inl b ∈ roster i t
    · exact initial b live s leak
    exact ini (mem_sdiff.mpr ⟨mem_chosen.mpr on,live⟩)
  intro j on
  by_cases live : Sum.inr j ∈ roster i t
  · exact enough_row run.log.toActual hit leak (run.roster_recent hit.2.2 live)
  exact row j (mem_sdiff.mpr ⟨mem_chosen.mpr on,live⟩)

theorem ordered_full (order : Ordered i t) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔ InitialClear k i t := by
  rw [run.full_roster hit,and_iff_left (extra_clear_empty (run.ordered_extra hit.2.2 order))]

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
