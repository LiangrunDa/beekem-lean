module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewPair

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

def Anchored (t : Transcript (User m)) (b : User m) (s : View) :=
  Turns.shield t b (restart t s b) (counter t.log s b)

theorem anchored_iff (log : EntryLog t.dag t.log) (snap : Positive t.dag s) :
    Anchored t b s ↔ ∃ d, Timing.Checkpoint t.log d ∧
      Timing.JoinsBefore t.dag t.log d s b ∧
      Security.rotations t.log (t.dag.atEvent d) b ⊆ Security.rotations t.log s b := by
  have eq (d) (point : Timing.Checkpoint t.log d) :
      Timing.JoinsBefore t.dag t.log d s b ∧
          Security.rotations t.log (t.dag.atEvent d) b ⊆ Security.rotations t.log s b ↔
        restart t s b ≤ counter t.log (t.dag.atEvent d) b ∧
          counter t.log (t.dag.atEvent d) b ≤ counter t.log s b := by
    have pos := log.toActual.event point.2.1 point.2.2
    rw [before_iff snap,missing_iff log snap pos,not_lt,log.prefix_iff pos snap]
  exact ⟨fun ⟨d,p,h⟩ ↦ ⟨d,p,(eq d p).mpr h⟩,fun ⟨d,p,h⟩ ↦ ⟨d,p,(eq d p).mp h⟩⟩

theorem Anchored.enough (yes : Anchored t b s) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (leak : Query.compromise b s ∈ t.log)
    (lit : visible t s) : k ≤ Scan.later t.log s b (Scan.lastAdd t.log s b) := by
  have le := Turns.shield_gap log safe ⟨s,leak,lit,rfl⟩ yes
  have sum := Turns.restart_add t s b
  omega

def Covered (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ b, Sum.inl b ∈ roster i t → ∀ s, Query.compromise b s ∈ t.log →
    visible t s → Anchored t b s

def Mutual (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ b, Sum.inl b ∈ roster i t → ∀ s, Query.compromise b s ∈ t.log →
    visible t s → Shared t b s (t.dag.atEvent (i.val+1))

theorem Mutual.covered (yes : Mutual i t)
    (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) : Covered i t :=
  fun b on s leak lit ↦ (yes b on s leak lit).shield run hit on leak

theorem mutual_of_once (log : EntryLog t.dag t.log) (up : IsUpdate t.log (i.val+1))
    (once : ∀ b, Sum.inl b ∈ roster i t → Timing.Once t.log b) : Mutual i t :=
  fun b on _ leak _ ↦ of_once log (log.toActual.snapshot leak)
    (log.toActual.event (Nat.succ_pos _) up) (once b on)

theorem mutual_single (log : EntryLog t.dag t.log) (up : IsUpdate t.log (i.val+1))
    (once : SingleEntry t) : Mutual i t := mutual_of_once log up fun b _ ↦ once b

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
