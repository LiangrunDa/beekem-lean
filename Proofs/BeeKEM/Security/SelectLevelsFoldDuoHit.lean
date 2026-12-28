module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoGuard
public import Proofs.BeeKEM.Security.SelectLevelsReentryGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan

namespace Reentry

def PairHit (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ∃ b, roster i t = {.inl b, .inr i} ∧
    ∃ s, Query.compromise b s ∈ t.log ∧
      Scan.later t.log s b (Scan.lastAdd t.log s b) < k

variable {i : Slot q} {k : Nat} {t : Transcript (User m)}

theorem PairHit.initial (conflict : PairHit k i t) : InitialHit k i t := by
  obtain ⟨hit,b,eq,s,leak,lt⟩ := conflict
  exact ⟨hit,fun ok ↦ lt.not_ge (initial_clear_iff.mp ok b (by rw [eq]; simp) s leak)⟩

theorem InitialHit.pair (conflict : InitialHit k i t)
    (on : Sum.inr i ∈ roster i t) (few : (members i t).card ≤ 2) :
    PairHit k i t := by
  obtain ⟨hit,no⟩ := conflict
  rw [initial_clear_iff] at no
  push Not at no
  obtain ⟨b,live,s,leak,lt⟩ := no
  refine ⟨hit,b,?_,s,leak,lt⟩
  have sub : ({Sum.inl b,Sum.inr i} : Finset (Neighborhood.Coord m q)) ⊆ roster i t :=
    insert_subset live (singleton_subset_iff.mpr on)
  exact (eq_of_subset_of_card_le sub
    (le_trans (le_trans card_image_le few) (by simp))).symm

end Reentry

namespace Replay.RealLog

open Reentry

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t)
include run

theorem pair_hit (vis : LocalPeers i t) (few : (members i t).card ≤ 2) :
    InitialHit k i t ↔ PairHit k i t := by
  refine ⟨fun bad ↦ bad.pair ?_ few,PairHit.initial⟩
  rw [← run.local_roster bad.1.2.2 vis]
  exact mem_toRight.mp (LeafChoice.self_row hh i t)

theorem duo_hit (few : m ≤ 1) : InitialHit k i t ↔ PairHit k i t := by
  refine ⟨fun bad ↦ (run.pair_hit (run.duo_sees few bad.1.2.2).localPeers
    ((members_le i t).trans (Nat.succ_le_succ few))).mp bad,PairHit.initial⟩

theorem pair_required (vis : LocalPeers i t) (conflict : PairHit k i t) :
    ∃ b ∈ LeafChoice.blocked k t, chosen (required hh i t) = {.inl b, .inr i} := by
  obtain ⟨hit,b,eq,s,leak,lt⟩ := conflict
  refine ⟨b,?_,(run.local_roster hit.2.2 vis).trans eq⟩
  by_contra ok
  exact lt.not_ge (not_blocked.mp ok s leak)

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
