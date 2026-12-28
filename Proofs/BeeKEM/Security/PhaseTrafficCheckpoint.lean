module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatchRosterTime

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

variable {W : Nat} {F : Feature m q W}

variable {l : View}

structure Template (m q W : Nat) where
  first : Wide.Slot q → User m → Prop
  row : Wide.Slot q → Wide.Slot q → Fin W → Prop

variable {C : Template m q W}

def Hinted (F : Feature m q W) (C : Template m q W) (t : Trace m)
    (i j : Wide.Slot q) : Prop :=
  j < i ∧ C.row i j (label F t j)

noncomputable def Template.mask (C : Template m q W) (F : Feature m q W)
    (t : Trace m) (i : Wide.Slot q) : Mask m q := by
  classical
  exact ⟨fun x ↦ decide (C.first i x),fun j ↦ decide (j = i ∨ Hinted F C t i j)⟩

theorem first_iff : (C.mask F t i).initial x = true ↔ C.first i x := by
  classical
  simp [Template.mask]

theorem row_iff :
    (C.mask F t i).row j = true ↔ j = i ∨ Hinted F C t i j := by
  classical
  simp [Template.mask]

def Contains (F : Feature m q W) (C : Template m q W) (t : Trace m)
    (i : Wide.Slot q) : Prop :=
  (∀ x, RosterNeeds t.dag t.log i x → C.first i x) ∧
    ∀ j, RosterDepends t.dag t.log i j → j ≠ i → C.row i j (label F t j)

theorem Contains.row (ok : Contains F C t i) (path : RosterDepends t.dag t.log i j) :
    (C.mask F t i).row j = true := by
  apply row_iff.mpr
  rcases Finset.mem_insert.mp path.in_view with eq | past
  · exact .inl (Fin.ext (Nat.succ.inj eq))
  have lt : j < i := Nat.lt_of_succ_lt_succ (t.dag.ranked past)
  exact .inr ⟨lt,ok.2 _ path lt.ne⟩

def At (t : Trace m) (x : User m) (l : View) (d : Nat) : Prop :=
  Timing.Checkpoint t.log d ∧ (∃ e ∈ l, IsUpdate t.log e) ∧
    Timing.Received t.dag t.log x l d

theorem At.witness (ok : At t x l d) (log : Timing.EntryLog t.dag t.log)
    (leak : Query.compromise x l ∈ t.log) :
    Timing.Witness t.dag t.log d x l :=
  Timing.Witness.of_counter log ok.1 leak ok.2.1
    ((log.counter_le_iff (log.toActual.event ok.1.2.1 ok.1.2.2)
      (log.toActual.snapshot leak)).mpr ok.2.2)

def Seen (F : Feature m q W) (C : Template m q W) (t : Trace m)
    (i : Wide.Slot q) : Prop :=
  ∀ x l, Query.compromise x l ∈ t.log →
    (C.first i x → ∃ d, At t x l d ∧ Timing.JoinsBefore t.dag t.log d l x) ∧
    ∀ j, Hinted F C t i j → j.val+1 ∈ l → Query.update x (j.val+1) ∈ t.log →
      (∃ d, At t x l d ∧ j.val+1 ∈ t.dag.atEvent d) ∨
        ∃ d, Timing.Checkpoint t.log d ∧ d ∈ l ∧ d ∉ t.dag.past (j.val+1)

theorem Seen.wallet (ok : Seen F C t i) (log : Timing.EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (ask : Timing.Asked t.log (i.val+1)) :
    (C.mask F t i).OutsideWallet t.log k := by
  intro x l leak
  obtain ⟨start,steps⟩ := ok x l leak
  constructor
  · intro flag
    obtain ⟨a,record,order⟩ := start (first_iff.mp flag)
    rw [Scan.later_eq]
    exact (record.witness log leak).leaf_count log.toActual safe leak order
  intro j flag present sent
  rcases row_iff.mp flag with rfl | hit
  · refine le_trans ?_ Scan.later_le
    rw [Scan.later_eq]
    have last := Archive.LastRotation.self t.dag t.log (j.val+1) x
    exact (Timing.Witness.of_latest ask present sent last).row_count log.toActual safe
      leak present sent last.1
  rcases steps j hit present sent with ⟨a,record,past⟩ | ⟨d,point,got,order⟩
  · refine le_trans ?_ Scan.later_le
    rw [Scan.later_eq]
    exact (record.witness log leak).row_count log.toActual safe leak present sent past
  exact (Common.Interval.suffix_rotation log.toActual leak present sent point got order).bound
    safe leak (log.closed x l leak)

structure Fits (F : Feature m q W) (C : Template m q W) (k : Nat) (t : Trace m)
    (i : Wide.Slot q) : Prop where
  contains : Contains F C t i
  wallet : (C.mask F t i).OutsideWallet t.log k

theorem Fits.clear (ok : Fits F C k t i) : (rosterLeast t.dag t.log i).OutsideWallet t.log k :=
  ok.wallet.down (fun _ mem ↦ first_iff.mpr (ok.contains.1 _ (rosterLeast_initial.mp mem)))
    (fun _ mem ↦ ok.contains.row (rosterLeast_row.mp mem))

def Suitable (F : Feature m q W) (C : Fin (r+2) → Template m q W) (k : Nat) (t : Trace m) :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i → ∃ a, Fits F (C a) k t i

def Checked (F : Feature m q W) (C : Fin (r+2) → Template m q W) (t : Trace m) :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    ∃ a, Contains F (C a) t i ∧ Seen F (C a) t i

variable {H : Fin (r+2) → Template m q W}

theorem Checked.suitable (ok : Checked F H t) (log : Timing.EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) : Suitable F H k t := by
  intro i target
  obtain ⟨a,contains,seen⟩ := ok _ target
  exact ⟨a,contains,seen.wallet log safe (Targets.checkpoint target).1⟩

theorem Suitable.clear (ok : Suitable F H k t) :
    Common.clear q (Common.all m) k t = true := by
  rw [Common.clear_iff_each]
  intro i target
  obtain ⟨_,fit⟩ := ok _ target
  exact Scan.outsideWallet_iff.mpr fit.clear

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
