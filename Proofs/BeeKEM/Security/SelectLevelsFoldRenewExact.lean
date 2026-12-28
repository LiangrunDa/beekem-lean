module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Timing (counter Positive EntryLog)
open Turns (atSlot restart visible)

namespace Renewal

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k w : Nat}
    {s v : View} {b : User m} {e d : Nat}

def Discrepancy (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ b, Sum.inl b ∈ roster i t ∧ ∃ s, Query.compromise b s ∈ t.log ∧ visible t s ∧
    ¬ Anchored t b s ∧ (Lag k i t b s ∨ Excess k i t b s)

def Conflict (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ (Unseen i t ∨ Discrepancy k i t)

theorem Covered.no_discrepancy (ok : Covered i t) : ¬ Discrepancy k i t := by
  rintro ⟨b,on,s,leak,lit,absent,_⟩
  exact absent (ok _ on _ leak lit)

theorem unseen_hit (pos : 0 < k) (bad : Unseen i t) : ¬ InitialClear k i t := by
  obtain ⟨b,s,leak,on,dark⟩ := bad
  intro clear
  have le := initial_clear_iff.mp clear b on s leak
  have zero : counter t.log s b = 0 := Turns.zero_of_blind dark
  have eq := Turns.restart_add t s b
  omega

theorem cold_hit (pos : 0 < k) (bad : Cold k i t) : Reentry.InitialHit k i t :=
  ⟨bad.1,unseen_hit pos bad.2⟩

variable (run : Replay.RealLog q hh k t) (pos : 0 < k)
include run pos

theorem initial_iff (hit : Screen.Accept k i.val t) :
    ¬ InitialClear k i t ↔ Unseen i t ∨ Discrepancy k i t := by
  constructor
  · intro no
    rw [initial_clear_iff] at no
    push Not at no
    obtain ⟨b,on,s,leak,bad⟩ := no
    by_cases lit : visible t s
    · exact .inr ⟨b,on,s,leak,lit,fun yes ↦
        bad.not_ge (yes.enough run.log hit.1.1 leak lit),(split run hit on leak lit).mp bad⟩
    exact .inl ⟨b,s,leak,on,lit⟩
  rintro (dark | ⟨b,on,s,leak,lit,_,bad⟩)
  · exact unseen_hit pos dark
  exact fun ok ↦ ((split run hit on leak lit).mpr bad).not_ge (initial_clear_iff.mp ok b on s leak)

theorem initial_hit : Reentry.InitialHit k i t ↔ Conflict k i t :=
  and_congr_right fun hit ↦ initial_iff run pos hit

theorem clear_iff (hit : Screen.Accept k i.val t) (ok : Covered i t) :
    InitialClear k i t ↔ ¬ Unseen i t := by
  rw [← not_iff_not,initial_iff run pos hit,not_not,or_iff_left ok.no_discrepancy]

theorem hit_iff (ok : Covered i t) : Reentry.InitialHit k i t ↔ Cold k i t := by
  rw [initial_hit run pos,Conflict,Cold,or_iff_left ok.no_discrepancy]

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
