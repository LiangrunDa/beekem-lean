module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Common.Pack (Labeling)

namespace TracePlan

variable {i : Slot q} {t : Transcript (User m)} {k : Nat}

def CandidatesClear (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ a ∈ candidates i t, Labeling.permitted k t a = true

theorem LocalPeers.clear (vis : LocalPeers i t) (k : Nat) : CandidatesClear k i t := by
  intro a ha
  rw [vis.empty] at ha
  exact (notMem_empty _ ha).elim

end TracePlan

namespace Replay.RealLog

open TracePlan

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run

include up in
theorem chosen_candidates : chosen (required hh i t) ⊆ roster i t ∪ candidates i t := by
  intro a on
  by_cases now : a ∈ roster i t
  · exact mem_union_left _ now
  exact mem_union_right _ (run.extra_subset_candidates up (mem_sdiff.mpr ⟨on,now⟩))

include up in
theorem card_candidates :
    (chosen (required hh i t)).card ≤ (members i t).card + (candidates i t).card :=
  ((card_le_card (run.chosen_candidates up)).trans (card_union_le ..)).trans
    (Nat.add_le_add_right card_image_le _)

include up in
theorem clear_extra (ok : CandidatesClear k i t) : ExtraClear hh k i t := by
  intro b s leak
  constructor
  · intro on
    exact Labeling.permitted_initial.mp (ok _ (run.extra_subset_candidates up on)) s leak
  intro j on seen rot
  exact Labeling.permitted_row.mp (ok _ (run.extra_subset_candidates up on)) b s leak seen rot

theorem clear_full (hit : Screen.Accept k i.val t) (ok : CandidatesClear k i t) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔ InitialClear k i t := by
  rw [run.full_roster hit,and_iff_left (run.clear_extra hit.2.2 ok)]

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
