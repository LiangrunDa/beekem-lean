module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditBlend

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same Chart same_slot)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {M : Mask m q} {C : Script m q R}

variable {base : Policy m q} {bad : User m → Nat → Prop}

theorem fits_chart (run : Replay.RealLog q hh k t) :
    fits (demand ((chart q bad).policy.atLog t) t b) (want hh i t b) (bans k t b) ↔
      (∀ r ∈ want hh i t b, ¬bad b r) ∧ ∀ r ∈ bans k t b, bad b r := by
  constructor
  · rintro ⟨sub,free⟩
    exact ⟨fun _ hr ↦ ((read_iff run).mp (sub hr)).2,fun _ hr ↦
      of_not_not fun no ↦ disjoint_left.mp free
        ((read_iff run).mpr ⟨real_ban run hr,no⟩) hr⟩
  rintro ⟨yes,no⟩
  exact ⟨fun _ mem ↦ (read_iff run).mpr ⟨present_of mem,yes _ mem⟩,
    disjoint_left.mpr fun _ mem ban ↦ ((read_iff run).mp mem).2 (no _ ban)⟩

theorem correct_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers ((replace C base).atLog t) hh k i t ↔
      Correct C (demand (base.atLog t) t) (want hh i t) (bans k t) := by
  rw [fits_iff run hit,Correct]
  apply forall_congr'
  intro b
  rw [read_replace run]
  split
  · exact fits_chart run
  exact Iff.rfl

def wrong (base : Policy m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  errors (demand (base.atLog t) t) (want hh i t) (bans k t)

def expense (base : Policy m q) (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  charge (wrong base hh k i t) (want hh i t) (bans k t)

theorem exact_expense (R : Nat) (base : Policy m q) (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) :
    (∃ C : Script m q R, Covers ((replace C base).atLog t) hh k i t) ↔
      Online.Cuts.Full hh k i t ∧ expense base hh k i t ≤ R := by
  rw [expense,wrong,← bill_eq (roof_le run hit)]
  constructor
  · rintro ⟨C,ok⟩
    exact ⟨Online.Cuts.full_of_cover run hit ok,lower ((correct_iff run hit).mp ok)⟩
  rintro ⟨full,le⟩
  have free := (Turns.outside_iff run.log).mp ((TracePlan.full_iff hh).mp full).2
  obtain ⟨C,yes⟩ := build (roof_le run hit) free le
  exact ⟨C,(correct_iff run hit).mpr yes⟩

theorem expense_zero (base : Policy m q) (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) :
    expense base hh k i t = 0 ↔ Covers (base.atLog t) hh k i t := by
  rw [← errors_empty run hit,expense,wrong]
  constructor
  · intro zero
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero ((count_le _ _ _).trans zero.le))
  intro empty
  simp [empty,charge]

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
