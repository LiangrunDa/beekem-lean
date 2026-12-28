module

public import Proofs.BeeKEM.PPT.Row
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCode

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window Phase.Traffic
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Lottery.Retry (mean mean_const)

def checkpointBook (m q : Nat → Nat) :
    Book m q (fun z ↦ q z + 2) (fun _ ↦ 2) where
  positive _ := Nat.succ_pos _
  rows _ z _ := Checkpoints.Rows.table (q z) (fun _ ↦ false)
  field _ z _ := Checkpoints.every (m z) (q z)
  routine _ z _ := ⟨Checkpoints.Rows.routine (q z) (fun _ ↦ false), m z + 12⟩
  read _ := Checkpoints.plainCode m q

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

theorem checkpoint_poly (pq : PolyBound q) : PolyBound (fun z ↦ q z + 2) :=
  pq.add (PolyBound.const 2)

theorem checkpoint_fast (pm : PolyBound m) (q : Nat → Nat) : (checkpointBook m q).Fast :=
  ⟨_, _, PolyBound.const 1, pm.add (PolyBound.const 12), fun _ z _ _ ↦
    ⟨le_rfl, le_rfl, Checkpoints.Rows.within (q z) (fun _ ↦ false), fun _ _ _ _ ↦ le_rfl⟩⟩

def Notified (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (Y : Training.Panel.Players P bits m q) : Prop :=
  ∀ a j z ω b, 1 ≤ a →
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
    Game.Accept a true t →
      Checkpoints.Reports (Checkpoints.every (m z) (q z)) (fun _ ↦ True) t

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {Y : Training.Panel.Players P bits m q}

theorem Notified.pass (ok : Notified hh S f Y) (a j z : Nat)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool) (ha : 1 ≤ a) :
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
    Game.Accept a true t → (checkpointBook m q).Pass j z a t := by
  intro t hit
  have log : Timing.EntryLog t.dag t.log := Timing.entries_derived _ _ _ _ _ _
  have re : Replayed t := Replayed.derived _ _ _ _ _ _ _
  have direct : Checkpoints.Direct (Checkpoints.every (m z) (q z))
      (Checkpoints.Check.preMark (fun _ ↦ false)) t :=
    ⟨fun _ _ _ ↦ Bool.false_ne_true, fun _ _ _ ↦ rfl⟩
  have reports : Checkpoints.Reports (Checkpoints.every (m z) (q z))
      (Checkpoints.Check.preMark (fun _ ↦ false)) t := by
    have keep : Checkpoints.Check.preMark (fun _ : User (m z) ↦ false) = fun _ ↦ True := by
      funext x
      simp [Checkpoints.Check.preMark]
    rw [keep]
    exact ok a j z ω b ha hit
  have good := (Checkpoints.certified direct reports log.toActual).suitable log hit.1
  exact Book.register re (Checkpoints.Rows.exists_between good direct
    (Checkpoints.Rows.Previous.plain t))

theorem Notified.of_notices
    (notices : ∀ a j z ω b, 1 ≤ a →
      let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
      Game.Accept a true t → Checkpoints.Notices (q z) (fun _ ↦ False) t) :
    Notified hh S f Y := by
  intro a j z ω b ha t hit
  simpa only [not_false_eq_true] using
    (notices a j z ω b ha hit).reports (F := Checkpoints.every (m z) (q z))

theorem Notified.of_delivery
    (delivery : ∀ a j z ω b, 1 ≤ a →
      let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
      Game.Accept a true t →
        (∀ x l, Query.compromise x l ∈ t.log → Timing.InOrder t.log l x) ∧
          Timing.LastSeen t.log) :
    Notified hh S f Y := by
  apply Notified.of_notices
  intro a j z ω b ha t hit
  obtain ⟨ordered, later⟩ := delivery a j z ω b ha hit
  exact (Checkpoints.open_late ordered later).2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem checkpoint_zero (r : Nat → Nat) (ok : Notified hh S f Y) (z k : Nat) (hk : 1 ≤ k) :
    (checkpointBook m q).residual hh S f r Y z k = 0 := by
  have none (j : Nat) (b : Bool) :
      {ω | let a := Phase.cap (q z + 1) k
           let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
           Game.Accept a true t ∧ ¬ (checkpointBook m q).Pass j z a t} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨hit, miss⟩
    exact miss (ok.pass _ j z ω b (Phase.cap_pos _ hk) hit)
  unfold Book.residual Phase.Randomize.avg
  refine (congrArg mean (funext fun j ↦ ?_)).trans (mean_const (Phase.Private.positive r z) 0)
  simp [Book.lost, BatchFit.Prune.Cap.amount, none, diff]

end Proofs.BeeKEM.Security.PPT
