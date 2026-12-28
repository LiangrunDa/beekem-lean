module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointMain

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

def flag (q : Nat) (keep : User m → Prop) : Template m q 2 :=
  ⟨fun _ ↦ keep,fun _ _ v ↦ v = 1⟩

structure Direct (F : Feature m q 2) (keep : User m → Prop) (t : Trace m) : Prop where
  starts : ∀ i : Wide.Slot q, ∀ x, RosterInitial t.dag t.log i x → keep x
  posted : ∀ i j : Wide.Slot q, RosterRow t.dag t.log i j → label F t j = 1

theorem Direct.contains (ok : Direct F keep t) (i : Wide.Slot q) :
    Contains F (flag q keep) t i := by
  constructor
  · rintro x ⟨j,_,leaf⟩
    exact ok.starts _ _ leaf
  intro j path ne
  rcases path.cases_tail with eq | ⟨p,_,edge⟩
  · exact (ne eq).elim
  exact ok.posted p j edge

def Sent (F : Feature m q 2) (keep : User m → Prop) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, ∀ x, Query.update x (i.val+1) ∈ t.log →
    ∀ y, y ≠ x → Roster.active t.dag t.log (i.val+1) y = true →
      (keep y ∨ Renewed t.log (t.dag.past (i.val+1)) y) ∧
      ∀ j : Wide.Slot q, j.val+1 ∈ t.dag.past (i.val+1) →
        Query.update y (j.val+1) ∈ t.log →
        (∀ e ∈ t.dag.past (i.val+1), Query.update y e ∈ t.log → e ≤ j.val+1) →
        label F t j = 1

theorem active_of_source {p : Option Nat} (h : Roster.source t.dag t.log d y = some p) :
    Roster.active t.dag t.log d y = true := by
  simp only [Roster.active,Roster.source] at *
  cases h₁ : Roster.stamp t.dag t.log d y <;> simp_all

theorem Sent.direct (ok : Sent F keep t) : Direct F keep t := by
  constructor
  · rintro i y ⟨⟨x,up,other,_,cold⟩,tag⟩
    exact (ok i x up y other (active_of_source tag)).1.resolve_right cold
  rintro i j ⟨x,y,up,other,past,rot,last,tag⟩
  exact (ok i x up y other (active_of_source tag)).2 j past rot
    (fun d hd ↦ last.2 d (Finset.mem_insert_of_mem hd))

def Before (F : Feature m q 2) (t : Trace m) (i : Wide.Slot q) (x : User m)
    (l : View) (j : Wide.Slot q) : Prop :=
  j < i ∧ label F t j = 1 ∧ j.val+1 ∈ l ∧ Query.update x (j.val+1) ∈ t.log

def Empty (F : Feature m q 2) (keep : User m → Prop) (t : Trace m) (i : Wide.Slot q)
    (x : User m) (l : View) : Prop :=
  ¬keep x ∧ ∀ j, ¬ Before F t i x l j

def SentBetween (F : Feature m q 2) (keep : User m → Prop) (t : Trace m)
    (i : Wide.Slot q) (x : User m) (l : View) : Prop :=
  ∃ d, At t x l d ∧ (keep x → Timing.JoinsBefore t.dag t.log d l x) ∧
    ∀ j, Before F t i x l j → j.val+1 ∈ t.dag.atEvent d

def Received (F : Feature m q 2) (keep : User m → Prop) (t : Trace m)
    (i : Wide.Slot q) (x : User m) (l : View) : Prop :=
  ∃ d, Timing.Checkpoint t.log d ∧ d ∈ l ∧
    (keep x → Timing.JoinsBefore t.dag t.log d l x) ∧
    ∀ j, Before F t i x l j → d ∉ t.dag.past (j.val+1)

def Reports (F : Feature m q 2) (keep : User m → Prop) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    ∀ x l, Query.compromise x l ∈ t.log →
      Empty F keep t i x l ∨ SentBetween F keep t i x l ∨ Received F keep t i x l

theorem Reports.seen (ok : Reports F keep t) (log : Timing.Actual t.dag t.log)
    (hit : Targets (Common.all m) t.log i) : Seen F (flag q keep) t i := by
  intro x l leak
  rcases ok i hit x l leak with ⟨absent,no⟩ | ⟨d,atD,first,rows⟩ | ⟨d,pt,got,first,rows⟩
  · exact ⟨fun h ↦ (absent h).elim,fun j active seen up ↦
      (no j ⟨active.1,active.2,seen,up⟩).elim⟩
  · exact ⟨fun h ↦ ⟨d,atD,first h⟩,fun j active seen up ↦
      .inl ⟨d,atD,rows j ⟨active.1,active.2,seen,up⟩⟩⟩
  have atD : At t x l d :=
    ⟨pt,⟨d,got,pt.2.2⟩,fun _ mem _ ↦ t.dag.event_subset (log.closed x l leak) got mem⟩
  exact ⟨fun h ↦ ⟨d,atD,first h⟩,fun j active seen up ↦
    .inr ⟨d,pt,got,rows j ⟨active.1,active.2,seen,up⟩⟩⟩

theorem certified (ready : Direct F keep t) (ok : Reports F keep t)
    (log : Timing.Actual t.dag t.log) :
    Checked (r := 0) F (fun _ ↦ flag q keep) t :=
  fun i hit ↦ ⟨0,ready.contains i,ok.seen log hit⟩

theorem Empty.of_none (off : ¬keep x)
    (none : ∀ e ∈ l, Query.update x e ∉ t.log) : Empty F keep t i x l :=
  ⟨off,fun _ h ↦ none _ h.2.2.1 h.2.2.2⟩

theorem Received.of_late (pt : Timing.Checkpoint t.log d) (got : d ∈ l)
    (order : keep x → Timing.JoinsBefore t.dag t.log d l x) (le : i.val+1 ≤ d) :
    Received F keep t i x l := by
  refine ⟨d,pt,got,order,?_⟩
  intro j mem early
  exact (t.dag.ranked early).not_ge ((Nat.succ_le_succ mem.1.le).trans le)

theorem Received.of_target (hit : Targets (Common.all m) t.log i) (got : i.val+1 ∈ l)
    (early : keep x → Timing.InOrder t.log l x) : Received F keep t i x l :=
  .of_late (Targets.checkpoint hit) got (fun yes ↦ (early yes).before _ _) le_rfl

theorem SentBetween.of_count (log : Timing.EntryLog t.dag t.log)
    (leak : Query.compromise x l ∈ t.log) (pt : Timing.Checkpoint t.log d)
    (seen : ∃ e ∈ l, IsUpdate t.log e)
    (order : keep x → Timing.JoinsBefore t.dag t.log d l x)
    (hi : Timing.counter t.log (t.dag.atEvent d) x ≤ Timing.counter t.log l x)
    (lo : ∀ j, Before F t i x l j →
      ordinal t.log x j ≤ Timing.counter t.log (t.dag.atEvent d) x)
    (serial : Serial 1 t.log) : SentBetween F keep t i x l := by
  have atD := log.toActual.event pt.2.1 pt.2.2
  have received := (log.counter_le_iff atD (log.toActual.snapshot leak)).mp hi
  refine ⟨d,⟨pt,seen,received⟩,order,?_⟩
  intro j h
  let up := h.2.2.2
  have fromJ := log.toActual.event (Nat.succ_pos j.val) ⟨x,up⟩
  have latest := Archive.LastRotation.self t.dag t.log (j.val+1) x
  have same := count_latest log serial fromJ latest.1 up latest.2
  exact (log.counter_le_iff fromJ atD).mp (same.ge.trans (lo j h)) _ latest.1 up

theorem SentBetween.of_last (log : Timing.EntryLog t.dag t.log)
    (leak : Query.compromise x l ∈ t.log) (seen : a.val+1 ∈ l)
    (sent : Query.update x (a.val+1) ∈ t.log)
    (asked : Timing.Asked t.log (a.val+1))
    (order : keep x → Timing.InOrder t.log l x)
    (last : ∀ j, Before F t i x l j → j ≤ a) :
    SentBetween F keep t i x l := by
  have pt : Timing.Checkpoint t.log (a.val+1) := ⟨asked,Nat.succ_pos _,x,sent⟩
  have received : At t x l (a.val+1) :=
    ⟨pt,⟨_,seen,x,sent⟩,fun _ mem _ ↦ t.dag.event_subset (log.closed x l leak) seen mem⟩
  refine ⟨_,received,fun h ↦ (order h).before _ _,?_⟩
  intro j mem
  exact log.prefix (log.toActual.event pt.2.1 pt.2.2) (Finset.mem_insert_self ..)
    sent (Nat.succ_pos _) mem.2.2.2 (Nat.succ_le_succ (last j mem))

theorem of_batches (ok : Names.Batch.Aligned F t) : Direct F (fun _ ↦ True) t := by
  refine ⟨fun _ _ _ ↦ trivial,?_⟩
  rintro i j ⟨x,y,up,other,_,_,_,tag⟩
  rcases ok i x up y other with ⟨_,eq⟩ | ⟨a,_,mark,eq⟩
  · cases tag.symm.trans eq
  have h : j = a := Fin.ext (Nat.succ.inj (Option.some.inj (Option.some.inj (tag.symm.trans eq))))
  exact h.symm ▸ mark

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
