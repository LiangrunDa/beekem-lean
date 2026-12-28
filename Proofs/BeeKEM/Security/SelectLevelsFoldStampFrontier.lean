module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampAllowed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan
open Common.Pack (Labeling)
open Online

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

noncomputable def frontier (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Finset (Coord m q) := by
  classical
  exact univ.filter fun b ↦ Labeling.permitted k t b = false ∧
    ∃ a ∈ usable k i t, Step i t a b

theorem mem_frontier : b ∈ frontier k i t ↔ Labeling.permitted k t b = false ∧
    ∃ a ∈ usable k i t, Step i t a b := by
  classical
  rw [frontier,mem_filter,and_iff_right (mem_univ _)]

theorem frontier_sub : frontier k i t ⊆ reached i t \ roster i t := by
  intro b hb
  obtain ⟨_,a,ha,edge⟩ := mem_frontier.mp hb
  exact mem_sdiff.mpr ⟨mem_reached.mpr (.step (mem_usable.mp ha).seen edge),
    (mem_flagged.mp edge.flagged).1⟩

theorem stops : Disjoint (frontier k i t) (usable k i t) :=
  disjoint_left.mpr fun _ bad ok ↦ Bool.noConfusion
    ((mem_frontier.mp bad).1.symm.trans (mem_usable.mp ok).permitted)

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem roster_allowed (clear : InitialClear k i t) : roster i t ⊆ usable k i t := by
  intro a ha
  refine mem_usable.mpr (.start ha ?_)
  cases a with
  | inl x => exact Labeling.permitted_initial.mpr (initial_clear_iff.mp clear x ha)
  | inr j =>
    apply Labeling.permitted_row.mpr
    intro x s leak seen up
    exact enough_row run.log.toActual hit leak (run.roster_recent hit.2.2 ha) seen up

theorem frontier_iff : Cuts.Full hh k i t ↔
    InitialClear k i t ∧ Disjoint (frontier k i t) (extra hh i t) := by
  constructor
  · intro full
    exact ⟨((run.full_roster hit).mp full).1,
      stops.mono_right (sdiff_subset.trans ((full_usable run hit).mp full))⟩
  rintro ⟨clear,free⟩
  rw [full_usable run hit]
  suffices ∀ n : Nat, ∀ b ∈ chosen (required hh i t), q+1 - number b = n →
      b ∈ usable k i t from fun a on ↦ this _ a on rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hb eq
    by_cases now : b ∈ roster i t
    · exact roster_allowed run hit clear now
    have outside : b ∈ extra hh i t := mem_sdiff.mpr ⟨hb,now⟩
    obtain ⟨c,hc,edge⟩ := prev run hit.2.2 outside
    have le := number_le c
    have lt := (edge.data run hit.2.2).1
    have active := ih (q+1-number c) (by omega) c hc rfl
    apply mem_usable.mpr
    refine .step (mem_usable.mp active) edge (Bool.eq_true_of_not_eq_false fun bad ↦ ?_)
    exact disjoint_left.mp free (mem_frontier.mpr ⟨bad,c,active,edge⟩) outside

theorem full_of_empty (empty : frontier k i t = ∅) :
    Cuts.Full hh k i t ↔ InitialClear k i t := by
  simp [frontier_iff run hit,empty]

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
