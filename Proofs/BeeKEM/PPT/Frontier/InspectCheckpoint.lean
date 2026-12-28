module

public import Proofs.BeeKEM.PPT.Frontier.InspectSingle
public import Proofs.BeeKEM.PPT.Checkpoint
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window Phase.Traffic

private def flags (M Q : Nat) :=
  Checkpoints.Rows.table Q (fun _ : User M ↦ false)

private theorem checkpoint_row (b : Fin (Q+2)) (j : Wide.Slot Q) (xs : List (Query (User M))) :
    (Guard.localMask (flags M Q) (Checkpoints.every M Q) b xs).row j = true ↔ j.val+1 ≤ b.val := by
  simp [Guard.localMask, flags, Checkpoints.Rows.table, Pack.Feature.cut,
    Pack.Feature.unpack_key, Checkpoints.every]
  omega

theorem checkpoint_read (b : Fin (Q+2)) (i : Wide.Slot Q) (xs : List (Query (User M))) :
    (Guard.program (Checkpoints.Rows.table Q (fun _ ↦ false))
      (Checkpoints.every M Q)).read b i xs = decide (i.val+1 ≤ b.val) := by
  rw [Bool.eq_iff_iff]
  simp only [Guard.program, Guard.subset_iff, decide_eq_true_eq]
  constructor
  · intro h
    exact (checkpoint_row b i xs).mp (h.2 i (rosterLeast_active _ _ _))
  · intro le
    refine ⟨fun x _ ↦ ?_, fun j hit ↦ (checkpoint_row b j xs).mpr ?_⟩
    · change (decide (0 < b.val) && !false) = true
      have : 0 < b.val := by omega
      simp [this]
    · have jle : j ≤ i := (rosterLeast_row.mp hit).depends.le
      exact (Nat.succ_le_succ jle).trans le

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def checkpoint (m q r : Nat → Nat) : RowsCode r (checkpointBook m q) where
  start y := decide (0 < y.1.2)
  decideRow y := decide (y.2 + 1 ≤ y.1.2)
  startTime := unary_lt' (.const 0) (ComputableInPolyTime.fst requestEncoding encUnary).snd'
  readTime := unary_le'
    (unary_add' (ComputableInPolyTime.snd (encProd logEncoding encUnary) encUnary) (.const 1))
    (ComputableInPolyTime.fst (encProd logEncoding encUnary) encUnary).snd'
  initial t src l x := by
    change decide (0 < l.val) = (decide (0 < l.val) && !false)
    simp
  read t src log h l i := (checkpoint_read l i (Pack.throughRow i log.log)).symm

theorem raw_checkpoint (p : Inputs S W m q r) (c : Bool) :
    RawAudit p (channel S W m) (historyHost W m q)
      ((checkpoint m q r).inspector p.size c) (checkpointBook m q) c :=
  (checkpoint m q r).rawAudit p c

theorem flex_checkpoint (p : Inputs S W m q r) (c : Bool) :
    FlexAudit p (channel S W m) (historyHost W m q)
      ((checkpoint m q r).inspector p.size c) (checkpointBook m q) c :=
  (checkpoint m q r).flexAudit p c

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
