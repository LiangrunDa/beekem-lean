module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookSchedule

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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {lo : Wide.Slot q} {l : View}

def gate (m : Nat) (lo : Wide.Slot q) : Feature m q 2 :=
  ⟨fun j _ ↦ if lo ≤ j then 1 else 0⟩

theorem gate_on : label (gate m lo) t j = 1 ↔ lo ≤ j := by
  simp [Names.label,gate]

def Fresh (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m)
    (d : Nat) (x : User m) : Prop :=
  (preMark early x ∧ Roster.source t.dag t.log d x = some none) ∨
  ∃ e ∈ t.dag.past d, lo.val+1 ≤ e ∧ Query.update x e ∈ t.log ∧
    (preMark early x ∨ ∀ a ∈ t.dag.past d, ∀ y, Query.add y x a ∈ t.log → a < e)

theorem Fresh.of_initial (actual : Truth t) (up : Query.update y d ∈ t.log)
    (pos : 0 < d) (ne : x ≠ y) (known : Roster.active t.dag t.log d x = true)
    (use : preMark early x) (none : ∀ e ∈ t.dag.past d, Query.update x e ∉ t.log) :
    Fresh lo early t d x := by
  refine .inl ⟨use,?_⟩
  cases eq : Roster.source t.dag t.log d x with
  | none =>
    simp only [Roster.source] at eq
    simp only [Roster.active] at known
    cases src : Roster.stamp t.dag t.log d x <;> simp_all
  | some a =>
    cases a with
    | none => rfl
    | some e =>
      obtain ⟨_,he,rot,_⟩ := actual.current d pos y x up ne e eq
      exact (none e he rot).elim

theorem Fresh.first (ok : Fresh lo early t d x) (actual : Truth t)
    (pos : 0 < d) (up : IsUpdate t.log d)
    (tag : Roster.source t.dag t.log d x = some none) : preMark early x := by
  rcases ok with ⟨start,_⟩ | ⟨e,mem,late,rot,use | after⟩
  · exact start
  · exact use
  exact ((actual.ground.cold d pos up x tag).2
    ⟨e,mem,(Nat.succ_pos _).trans_le late,rot,after⟩).elim

theorem Fresh.lower (ok : Fresh lo early t d x) (actual : Truth t)
    (pos : 0 < d) (up : Query.update y d ∈ t.log) (ne : x ≠ y)
    (tag : Roster.source t.dag t.log d x = some (some (j.val+1))) : lo ≤ j := by
  rcases ok with ⟨_,h⟩ | ⟨e,mem,late,rot,_⟩
  · cases tag.symm.trans h
  have last := (actual.current d pos y x up ne _ tag).2.2.2
  exact Nat.le_of_succ_le_succ (late.trans (last.2 e (Finset.mem_insert_of_mem mem) rot))

def Delivered (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    lo ≤ i ∧
    ∀ d ∈ t.dag.atEvent (i.val+1), lo.val+1 ≤ d →
      ∀ y, Query.update y d ∈ t.log →
      ∀ x, x ≠ y → Roster.active t.dag t.log d x = true → Fresh lo early t d x

theorem Delivered.sent (ok : Delivered lo early t)
    (real : Learning.Replayed t) (actual : Truth t) : SentAfter (gate m lo) early t := by
  intro i hit
  obtain ⟨hi,fresh⟩ := ok i hit
  refine ⟨gate_on.mpr hi,?_⟩
  intro j past mark y up x ne
  have ready := fresh (j.val+1) past (Nat.succ_le_succ (gate_on.mp mark)) y up x ne
  have eq := Guard.source_eq (i := j) (j := j) real ⟨y,up⟩ le_rfl x
  constructor
  · intro tag
    have src := eq.trans tag
    exact (ready (active_of_source src)).first actual (Nat.succ_pos _) ⟨y,up⟩ src
  intro a _ tag
  have src := eq.trans tag
  have higher := (ready (active_of_source src)).lower actual (Nat.succ_pos _) up ne src
  simp [gate,higher]

def DeliveredTo (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    ∀ x l, Query.compromise x l ∈ t.log →
      (early x = true ∧ ∀ d ∈ l, Query.update x d ∈ t.log → d ≤ lo.val ∨ i.val+1 ≤ d) ∨
      (i.val+1 ∈ l ∧ (preMark early x → Timing.JoinsBefore t.dag t.log (i.val+1) l x))

theorem DeliveredTo.notified (ok : DeliveredTo lo early t) : Notified (gate m lo) early t := by
  intro i hit x l leak
  rcases ok i hit x l leak with ⟨off,quiet⟩ | ⟨seen,order⟩
  · refine .inl ⟨not_not.mpr off,?_⟩
    intro j before
    have small : j.val < i.val := before.1
    have high : lo.val ≤ j.val := gate_on.mp before.2.1
    have side := quiet _ before.2.2.1 before.2.2.2
    omega
  exact .inr ⟨order,.inl seen⟩

def AtCut (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) : Prop :=
  Delivered lo early t ∧ DeliveredTo lo early t

theorem AtCut.schedule (ok : AtCut lo early t)
    (real : Learning.Replayed t) (actual : Truth t) : Schedule (gate m lo) early t :=
  ⟨ok.1.sent real actual,ok.2.notified⟩

theorem DeliveredTo.of_stages
    (stages : ∀ x l, Query.compromise x l ∈ t.log →
      (early x = true ∧ ∀ d ∈ l, Query.update x d ∈ t.log → d ≤ lo.val) ∨
      ((preMark early x → Timing.InOrder t.log l x) ∧
        ∀ i : Wide.Slot q, Targets (Common.all m) t.log i → i.val+1 ∈ l)) :
    DeliveredTo lo early t := by
  intro i hit x l leak
  rcases stages x l leak with ⟨off,quiet⟩ | ⟨order,got⟩
  · exact .inl ⟨off,fun d mem rot ↦ .inl (quiet d mem rot)⟩
  exact .inr ⟨got i hit,fun keep ↦ (order keep).before _ _⟩

theorem restored
    (late : ∀ i : Wide.Slot q, Targets (Common.all m) t.log i → lo ≤ i)
    (sent : ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
      ∀ d ∈ t.dag.atEvent (i.val+1), lo.val+1 ≤ d →
        ∀ y, Query.update y d ∈ t.log → ∀ x, x ≠ y →
          Roster.active t.dag t.log d x = true →
          ∃ e ∈ t.dag.past d, lo.val+1 ≤ e ∧ Query.update x e ∈ t.log ∧
            ∀ a ∈ t.dag.past d, ∀ z, Query.add z x a ∈ t.log → a < e)
    (received : ∀ x l, Query.compromise x l ∈ t.log →
      (∃ d ∈ l, lo.val+1 ≤ d ∧ Query.update x d ∈ t.log) →
      ∀ i : Wide.Slot q, Targets (Common.all m) t.log i → i.val+1 ∈ l) :
    AtCut lo (fun _ ↦ true) t := by
  constructor
  · intro i hit
    refine ⟨late i hit,?_⟩
    intro d mem bound y up x ne here
    obtain ⟨e,he,higher,rot,joins⟩ := sent i hit d mem bound y up x ne here
    exact .inr ⟨e,he,higher,rot,.inr joins⟩
  apply DeliveredTo.of_stages
  intro x l leak
  by_cases h : ∃ d ∈ l, lo.val+1 ≤ d ∧ Query.update x d ∈ t.log
  · exact .inr ⟨fun cold ↦ (cold rfl).elim,received x l leak h⟩
  exact .inl ⟨rfl,fun d mem rot ↦ Nat.le_of_not_gt fun lt ↦ h ⟨d,mem,lt,rot⟩⟩

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
