module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsHoles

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

def conflict (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ b r, r ∈ want hh i t b ∧ (b,r) ∈ table k t

def reject (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ conflict hh k i t

def occurs (t : Transcript (User m)) (p : User m → View → Prop) :=
  ∃ b s, Query.compromise b s ∈ t.log ∧ p b s

theorem conflict_iff : conflict hh k i t ↔ ¬ ∀ b, Disjoint (want hh i t b) (bans k t b) := by
  simp only [conflict,mem_table,disjoint_left]
  push Not
  simp only

theorem denied_iff (log : EntryLog t.dag t.log) :
    Participation.Denied hh k i t ↔ reject hh k i t := by
  unfold Participation.Denied reject
  exact and_congr_right fun hit ↦ (not_congr (checked_disjoint log hit)).trans conflict_iff.symm

theorem conflict_reasons (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) :
    conflict hh k i t ↔ TracePlan.Unrotated hh i t ∨
      occurs t (behind hh k i t) ∨ occurs t (rejoined hh k i t) := by
  have test : conflict hh k i t ↔ occurs t (fault hh k i t) := by
    rw [conflict_iff,← checked_disjoint run.log hit,checked_iff run.log hit,occurs]
    push Not
    rfl
  rw [test]
  constructor
  · rintro ⟨b,s,leak,bad⟩
    rcases (split_fault run hit pos leak).mp bad with ⟨none,on⟩|early|late
    · exact .inl ⟨b,s,leak,on,none⟩
    · exact .inr (.inl ⟨b,s,leak,early⟩)
    exact .inr (.inr ⟨b,s,leak,late⟩)
  rintro (⟨b,s,leak,on,none⟩|⟨b,s,leak,early⟩|⟨b,s,leak,late⟩)
  · exact ⟨b,s,leak,(split_fault run hit pos leak).mpr (.inl ⟨none,on⟩)⟩
  · exact ⟨b,s,leak,(split_fault run hit pos leak).mpr (.inr (.inl early))⟩
  exact ⟨b,s,leak,(split_fault run hit pos leak).mpr (.inr (.inr late))⟩

theorem conflict_ordered (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (order : ordered t) :
    conflict hh k i t ↔ TracePlan.Unrotated hh i t ∨ hole hh k i t := by
  rw [conflict_iff,← checked_disjoint run.log hit,checked_holes run hit pos order,
    ← not_or,not_not]

theorem clean_sufficient (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    {r a : Nat} (clean : ¬ conflict hh k i t)
    (small : min (Names.mandatory hh i t).card (LeafChoice.blocked k t).card ≤ r)
    (few : (Activity.earlier i t).card ≤ Nat.log (3*h) (a+1)) :
    SplitRows.enough q h k ((m+1)^r) (a+1) i t := by
  have old := (checked_disjoint run.log hit).mpr (not_not.mp (conflict_iff.not.mp clean))
  have good := Retention.mandatory hh ((run.checked hit).mpr old)
  have cost : SplitRows.rowFee hh k i t ≤ a+1 :=
    (SplitRows.row_height hh _ _ _).trans
      ((Nat.pow_le_pow_right (by positivity) few).trans (Nat.pow_log_le_self _ (Nat.succ_ne_zero _)))
  exact (SplitRows.enough_iff good cost).mpr (SplitRows.separate_count good small)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
