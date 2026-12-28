module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointFlag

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

def Rotated (q : Nat) (early : User m → Prop) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, ∀ x, Query.update x (i.val+1) ∈ t.log →
    ∀ y, y ≠ x → early y → Roster.active t.dag t.log (i.val+1) y = true →
      Renewed t.log (t.dag.past (i.val+1)) y

def Notices (q : Nat) (early : User m → Prop) (t : Trace m) : Prop :=
  ∀ x l, Query.compromise x l ∈ t.log →
    (early x ∧ ∀ e ∈ l, Query.update x e ∉ t.log) ∨
      ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
        ∃ d, Timing.Checkpoint t.log d ∧ d ∈ l ∧ i.val+1 ≤ d ∧
          (¬ early x → Timing.JoinsBefore t.dag t.log d l x)

def Open (q : Nat) (early : User m → Prop) (t : Trace m) : Prop :=
  Rotated q early t ∧ Notices q early t

variable {early : User m → Prop}

def every (m q : Nat) : Feature m q 2 := ⟨fun _ _ ↦ 1⟩

theorem Rotated.sent (h : Rotated q early t) :
    Sent (every m q) (fun x ↦ ¬ early x) t := by
  intro i x up y ne here
  refine ⟨?_,fun _ _ _ _ ↦ rfl⟩
  exact or_iff_not_imp_left.mpr fun allowed ↦ h i x up y ne (not_not.mp allowed) here

theorem Notices.reports (h : Notices q early t) :
    Reports F (fun x ↦ ¬ early x) t := by
  intro i hit x l leak
  rcases h x l leak with ⟨yes,none⟩ | after
  · exact .inl (.of_none (not_not.mpr yes) none)
  obtain ⟨d,pt,got,late,order⟩ := after i hit
  exact .inr (.inr (.of_late pt got order late))

def setup (q : Nat) (early : User m → Prop) : Template m q 2 :=
  flag q (fun x ↦ ¬ early x)

theorem Open.checked (h : Open q early t) (log : Timing.Actual t.dag t.log) :
    Checked (r := 0) (every m q) (fun _ ↦ setup q early) t :=
  certified h.1.sent.direct h.2.reports log

theorem Open.clear (h : Open q early t) (log : Timing.EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) : Common.clear q (Common.all m) k t = true :=
  ((h.checked log.toActual).suitable log safe).clear

theorem Notices.of_all
    (legal : ∀ x l, Query.compromise x l ∈ t.log →
      (early x ∧ ∀ e ∈ l, Query.update x e ∉ t.log) ∨
      ((¬early x → Timing.InOrder t.log l x) ∧
        ∀ d, Timing.Checkpoint t.log d → d ∈ l)) : Notices q early t := by
  intro x s leak
  exact (legal x s leak).imp_right fun h i hit ↦
    let cp := Targets.checkpoint hit
    ⟨_,cp,h.2 _ cp,le_rfl,fun no ↦ (h.1 no).before _ _⟩

theorem Notices.of_last
    (legal : ∀ x l, Query.compromise x l ∈ t.log →
      (early x ∧ ∀ e ∈ l, Query.update x e ∉ t.log) ∨
      ((¬early x → Timing.InOrder t.log l x) ∧ ∀ d, Timing.Checkpoint t.log d → Timing.Through t.log l d)) :
    Notices q early t := by
  intro x s leak
  rcases legal x s leak with warm | ⟨order,last⟩
  · exact .inl warm
  refine .inr fun i hit ↦ ?_
  obtain ⟨d,pt,seen,late⟩ := last _ (Targets.checkpoint hit)
  exact ⟨d,pt,seen,late,fun no ↦ (order no).before _ _⟩

theorem open_all
    (issued : Rotated q (fun _ ↦ True) t)
    (later : ∀ x l, Query.compromise x l ∈ t.log →
      (∃ j ∈ l, Query.update x j ∈ t.log) →
      ∀ d, Timing.Checkpoint t.log d → Timing.Through t.log l d) :
    Open q (fun _ ↦ True) t := by
  refine ⟨issued,?_⟩
  intro x l leak
  by_cases seen : ∃ j ∈ l, Query.update x j ∈ t.log
  · refine .inr fun i hit ↦ ?_
    obtain ⟨d,pt,got,late⟩ := later x l leak seen _ (Targets.checkpoint hit)
    exact ⟨d,pt,got,late,fun no ↦ (no trivial).elim⟩
  exact .inl ⟨trivial,fun j haveJ up ↦ seen ⟨j,haveJ,up⟩⟩

theorem open_late
    (ordered : ∀ x l, Query.compromise x l ∈ t.log → Timing.InOrder t.log l x)
    (later : Timing.LastSeen t.log) : Open q (fun _ ↦ False) t := by
  refine ⟨fun _ _ _ _ _ never ↦ never.elim,Notices.of_last ?_⟩
  exact fun x l leak ↦ .inr ⟨fun _ ↦ ordered x l leak,later x l leak⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
