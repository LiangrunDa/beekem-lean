module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewTarget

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

def Shared (t : Transcript (User m)) (b : User m) (s v : View) : Prop :=
  ¬ Missing t b s v ∧ ¬ Missing t b v s

theorem Shared.symm (yes : Shared t b s v) : Shared t b v s := ⟨yes.2,yes.1⟩

theorem shared_iff (log : EntryLog t.dag t.log)
    (left : Positive t.dag s) (right : Positive t.dag v) :
    Shared t b s v ↔ restart t s b ≤ counter t.log v b ∧
      restart t v b ≤ counter t.log s b := by
  rw [Shared,missing_iff log left right,missing_iff log right left,not_lt,not_lt]

theorem of_order (left : Positive t.dag s) (right : Positive t.dag v)
    (ord : Timing.InOrder t.log s b) (ord' : Timing.InOrder t.log v b) :
    Shared t b s v := by
  have never {s v : View} (view : Positive t.dag s) (ok : Timing.InOrder t.log s b) :
      ¬ Missing t b s v := by
    rintro ⟨j,hj,_⟩
    obtain ⟨seen,up,le⟩ := mem_earlier.mp hj
    exact le.not_gt ((Scan.lastAdd_lt (view.pos _ seen)).mpr (ok j seen up))
  exact ⟨never left ord,never right ord'⟩

theorem of_once (log : EntryLog t.dag t.log)
    (left : Positive t.dag s) (right : Positive t.dag v) (once : Timing.Once t.log b) :
    Shared t b s v :=
  of_order left right ((once.joined_first log).in_order left.pos)
    ((once.joined_first log).in_order right.pos)

theorem target_iff (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (on : Sum.inl b ∈ roster i t) (snap : Positive t.dag s) :
    Shared t b s (t.dag.atEvent (i.val+1)) ↔
      restart t s b ≤ atSlot t i b ∧ atSlot t i b ≤ counter t.log s b := by
  rw [shared_iff run.log snap (run.log.toActual.event (Nat.succ_pos _) up),
    target_restart run up on]
  rfl

theorem Shared.shield (yes : Shared t b s (t.dag.atEvent (i.val+1)))
    (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (on : Sum.inl b ∈ roster i t) (leak : Query.compromise b s ∈ t.log) :
    Turns.shield t b (restart t s b) (counter t.log s b) :=
  ⟨_,Turns.checkpoint hit,(target_iff run hit.2.2 on (run.log.toActual.snapshot leak)).mp yes⟩

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
