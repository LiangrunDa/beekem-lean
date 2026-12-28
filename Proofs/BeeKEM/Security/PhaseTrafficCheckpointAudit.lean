module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {keep : User m → Prop}

variable {l : View}

def Verified (F : Feature m q 2) (keep : User m → Prop) (t : Trace m) : Prop :=
  ∀ x l, Query.compromise x l ∈ t.log →
    (keep x → Timing.InOrder t.log l x ∧ ∃ d, At t x l d) ∧
    ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
      ∀ j, Before F t i x l j → Timing.Through t.log l (j.val+1)

theorem Verified.seen (ok : Verified F keep t)
    (hit : Targets (Common.all m) t.log i) : Seen F (flag q keep) t i := by
  intro x l leak
  obtain ⟨leaf,rows⟩ := ok x l leak
  constructor
  · intro first
    obtain ⟨order,d,pt⟩ := leaf first
    exact ⟨d,pt,order.before _ _⟩
  intro j h seen rot
  exact .inr ((rows i hit j ⟨h.1,h.2,seen,rot⟩).row le_rfl t.dag)

theorem Verified.checked (ok : Verified F keep t) (post : Direct F keep t) :
    Checked (r := 0) F (fun _ ↦ flag q keep) t :=
  fun i hit ↦ ⟨0,post.contains i,ok.seen hit⟩

theorem Verified.of_latest
    (initial : ∀ x l, Query.compromise x l ∈ t.log → keep x →
      Timing.InOrder t.log l x ∧ ∃ d, At t x l d)
    (last : ∀ x l, Query.compromise x l ∈ t.log →
      ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
      ∀ j, Before F t i x l j → (∀ a, Before F t i x l a → a ≤ j) →
        Timing.Asked t.log (j.val+1)) : Verified F keep t := by
  classical
  intro x l leak
  refine ⟨initial x l leak,?_⟩
  intro i hit j old
  let rows := Finset.univ.filter (Before F t i x l)
  have member (a) : a ∈ rows ↔ Before F t i x l a := by simp [rows]
  have mem := (member j).mpr old
  have nonempty : rows.Nonempty := ⟨j,mem⟩
  let b := rows.max' nonempty
  have atB : Before F t i x l b := (member b).mp (rows.max'_mem nonempty)
  have asked := last x l leak i hit b atB (fun a h ↦ rows.le_max' a ((member a).mpr h))
  exact ⟨_,⟨asked,Nat.succ_pos _,x,atB.2.2.2⟩,atB.2.2.1,Nat.succ_le_succ (rows.le_max' j mem)⟩

theorem Verified.of_marked
    (initial : ∀ x l, Query.compromise x l ∈ t.log → keep x →
      Timing.InOrder t.log l x ∧ ∃ d, At t x l d)
    (asked : ∀ j : Wide.Slot q, IsUpdate t.log (j.val+1) → label F t j = 1 →
      Timing.Asked t.log (j.val+1)) : Verified F keep t :=
  .of_latest initial fun x _ _ _ _ j h _ ↦ asked j ⟨x,h.2.2.2⟩ h.2.1

theorem At.of_missing (pt : Timing.Checkpoint t.log d)
    (seen : ∃ e ∈ l, IsUpdate t.log e)
    (cold : ∀ j ∈ t.dag.atEvent d, Query.update x j ∉ t.log) :
    At t x l d :=
  ⟨pt,seen,fun j mem rot ↦ (cold j mem rot).elim⟩

theorem At.of_own (log : Timing.Actual t.dag t.log)
    (leak : Query.compromise x l ∈ t.log) (pt : Timing.Checkpoint t.log d)
    (got : d ∈ l) : At t x l d :=
  ⟨pt,⟨d,got,pt.2.2⟩,fun _ mem _ ↦ t.dag.event_subset (log.closed x l leak) got mem⟩

theorem At.of_rank (log : Timing.EntryLog t.dag t.log)
    (leak : Query.compromise x l ∈ t.log) (pt : Timing.Checkpoint t.log d)
    (seen : ∃ e ∈ l, IsUpdate t.log e)
    (upper : Timing.counter t.log (t.dag.atEvent d) x ≤ Timing.counter t.log l x) :
    At t x l d :=
  ⟨pt,seen,(log.counter_le_iff (log.toActual.event pt.2.1 pt.2.2)
    (log.toActual.snapshot leak)).mp upper⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
