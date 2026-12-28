module

public import Proofs.BeeKEM.PPT.Checkpoint
public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoOnce
public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoCut

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private.Window Phase.Traffic Phase.Learning Phase.Learning.BatchFit.Prune

def focusTable (m q : Nat) : Pack.Online m q (q+3) where
  initial b _ := decide (b.val = q+2)
  read b i _ := decide (i.val+1 = b.val) || decide (b.val = q+2)

def focusRoutine (m q : Nat) : Pack.Meter.Routine (focusTable m q) where
  initial b _ := ⟨decide (b.val = q+2),2⟩
  read b i _ := ⟨decide (i.val+1 = b.val) || decide (b.val = q+2),4⟩
  initial_value _ _ := rfl
  read_value _ _ _ := rfl

def focusBook (m q : Nat → Nat) : Book m q (fun z ↦ q z+3) (fun _ ↦ 2) where
  positive _ := Nat.succ_pos _
  rows _ z _ := focusTable (m z) (q z)
  field _ z _ := Checkpoints.every (m z) (q z)
  routine _ z _ := ⟨focusRoutine (m z) (q z),4⟩
  read _ := Checkpoints.plainCode m q

theorem focus_fast (m q : Nat → Nat) : (focusBook m q).Fast :=
  ⟨_,_,PolyBound.const 1,PolyBound.const 4,fun _ _ _ _ ↦
    ⟨le_rfl,le_rfl,⟨fun _ _ ↦ show 2 ≤ 4 by decide,fun _ _ _ _ _ ↦ le_rfl⟩,
      fun _ _ _ _ ↦ le_rfl⟩⟩

section Local

variable {M Q k : Nat} {t : Transcript (User M)}

theorem focus_valid (log : Timing.EntryLog t.dag t.log) (safe : Game.Accept k true t)
    (free : ∀ i : Wide.Slot Q, Targets (Common.all M) t.log i →
      (∀ x, ¬ RosterInitial t.dag t.log i x) ∧ (∀ j : Wide.Slot Q, ¬ RosterRow t.dag t.log i j))
    (b : Fin (Q+2)) (pick : ∀ i : Wide.Slot Q, Targets (Common.all M) t.log i ↔ i.val+1 = b.val) :
    ValidMask (Common.all M) k t
      (((focusTable M Q).planWith (Checkpoints.every M Q).cut).selected b.castSucc t) := by
  have small : b.val ≠ Q+2 := Nat.ne_of_lt b.isLt
  have marked (i : Wide.Slot Q) :
      (((focusTable M Q).planWith (Checkpoints.every M Q).cut).selected b.castSucc t).row i = true ↔
        Targets (Common.all M) t.log i := by
    change (decide (i.val+1 = b.val) || decide (b.val = Q+2)) = true ↔ _
    simp [small, pick]
  refine ⟨fun i ↦ (marked i).mpr,?_,?_⟩
  · intro i use
    obtain ⟨initial,rows⟩ := free i ((marked i).mp use)
    exact ⟨fun x dep ↦ (initial x dep).elim, fun j dep ↦ (rows j dep).elim⟩
  · intro x s leak
    refine ⟨fun no ↦ (small (of_decide_eq_true no)).elim,?_⟩
    intro i use
    have ok := Agreement.Observe.Windows.Chrono.target_permitted
      log.toActual safe.1 ((marked i).mp use)
    exact Pack.Labeling.permitted_row.mp ok x s leak

end Local

variable {m q : Nat → Nat} {z k : Nat} {t : Transcript (User (m z))}

theorem focus_pass_clean (n : Nat) (re : Replayed t)
    (clean : ∀ x l, Query.compromise x l ∉ t.log) :
    (focusBook m q).Pass n z k t := by
  apply Book.register re
  let b := Fin.last (q z + 2)
  have on : decide (b.val = q z + 2) = true := by simp [b]
  have row (i : Wide.Slot (q z)) :
      (decide (i.val+1 = b.val) || decide (b.val = q z + 2)) = true := by simp [on]
  refine ⟨b,of_valid ?_⟩
  exact ⟨fun i _ ↦ row i,
    fun _ _ ↦ ⟨fun _ _ ↦ on,fun i _ ↦ row i⟩, fun x l leak ↦ (clean x l leak).elim⟩

theorem focus_pass_of_unique (n : Nat) (re : Replayed t) (log : Timing.EntryLog t.dag t.log)
    (safe : Game.Accept k true t)
    (single : ∀ i j : Wide.Slot (q z), Targets (Common.all (m z)) t.log i →
      Targets (Common.all (m z)) t.log j → i = j)
    (free : ∀ i : Wide.Slot (q z), Targets (Common.all (m z)) t.log i →
      (∀ x, ¬ RosterInitial t.dag t.log i x) ∧
      (∀ j : Wide.Slot (q z), ¬ RosterRow t.dag t.log i j)) :
    (focusBook m q).Pass n z k t := by
  apply Book.register re
  by_cases found : ∃ i : Wide.Slot (q z), Targets (Common.all (m z)) t.log i
  · obtain ⟨i,hit⟩ := found
    refine ⟨i.succ.castSucc,of_valid (focus_valid log safe free i.succ ?_)⟩
    intro j
    constructor
    · intro target
      rw [single j i target hit]
      rfl
    · intro eq
      have same : j = i := Fin.ext (Nat.succ.inj eq)
      exact same.symm ▸ hit
  · refine ⟨0,of_valid (focus_valid log safe free 0 ?_)⟩
    intro j
    exact ⟨fun target ↦ (found ⟨j,target⟩).elim,fun eq ↦ (Nat.succ_ne_zero j.val eq).elim⟩

theorem focus_pass (n : Nat) (re : Replayed t) (log : Timing.EntryLog t.dag t.log)
    (safe : Game.Accept k true t) (single : challengeCount t.log ≤ 1)
    (free : ∀ i : Wide.Slot (q z), Targets (Common.all (m z)) t.log i →
      (∀ x, ¬ RosterInitial t.dag t.log i x) ∧
      (∀ j : Wide.Slot (q z), ¬ RosterRow t.dag t.log i j)) :
    (focusBook m q).Pass n z k t :=
  focus_pass_of_unique n re log safe (fun _ _ ↦ Phase.Private.Single.unique single) free

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
