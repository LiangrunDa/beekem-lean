module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampInfo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

def Step (i : Slot q) (t : Transcript (User m)) (a b : Coord m q) : Prop :=
  ∃ j, a = .inr j ∧ Link i t j b ∧ b ∉ roster i t

inductive Seen (i : Slot q) (t : Transcript (User m)) : Coord m q → Prop where
  | start {a : Coord m q} (on : a ∈ roster i t) : Seen i t a
  | step {a b : Coord m q} (prev : Seen i t a) (edge : Step i t a b) : Seen i t b

noncomputable def reached (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) := by
  classical
  exact univ.filter (Seen i t)

theorem mem_reached : a ∈ reached i t ↔ Seen i t a := by
  classical
  rw [reached,mem_filter,and_iff_right (mem_univ _)]

theorem roster_sub : roster i t ⊆ reached i t :=
  fun _ on ↦ mem_reached.mpr (.start on)

theorem Step.flagged (edge : Step i t a b) : b ∈ flagged i t := by
  obtain ⟨_,_,link,miss⟩ := edge
  exact link.flagged miss

theorem upper : reached i t ⊆ roster i t ∪ flagged i t := by
  intro a ha
  cases mem_reached.mp ha with
  | start on => exact mem_union_left _ on
  | step _ edge => exact mem_union_right _ edge.flagged

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem Step.data (edge : Step i t a b) :
    number b < number a ∧ ∃ u x, owner t a = some u ∧ owner t b = some x ∧
      u ≠ x ∧ Alert i t (number a) x ∧ jump t a x = b := by
  obtain ⟨j,rfl,⟨x,hit,rfl⟩,_⟩ := edge
  obtain ⟨lt,own⟩ := info run up hit
  obtain ⟨u,sent,ne,_⟩ := hit.2
  exact ⟨lt,u,x,by simp [owner,sent,Roster.Event.author],own,ne,hit,rfl⟩

theorem prev (on : a ∈ extra hh i t) :
    ∃ b ∈ chosen (required hh i t), Step i t b a := by
  obtain ⟨j,deep,link⟩ := run.extra_link up on
  have pos : 0 < (required hh i t).keep j := lt_trans Nat.one_pos deep
  exact ⟨.inr j,mem_chosen.mpr (decide_eq_true pos),j,rfl,link,(mem_sdiff.mp on).2⟩

theorem covers : chosen (required hh i t) ⊆ reached i t := by
  intro a on
  apply mem_reached.mpr
  suffices ∀ n : Nat, ∀ b ∈ chosen (required hh i t), q+1 - number b = n → Seen i t b from
    this _ a on rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hb eq
    by_cases now : b ∈ roster i t
    · exact .start now
    obtain ⟨c,hc,edge⟩ := prev run up (mem_sdiff.mpr ⟨hb,now⟩)
    have le := number_le c
    have lt := (edge.data run up).1
    exact .step (ih (q+1-number c) (by omega) c hc rfl) edge

theorem extra_reached : extra hh i t ⊆ reached i t \ roster i t :=
  sdiff_subset_sdiff_left _ (covers run up)

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
