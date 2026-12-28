module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounter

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

namespace Counter

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {P : Plan m q} {l : View} {pre post : List (Query (User m))}

def Peer (P : Plan m q) (early : User m → Bool) (t : Trace m) (d : Nat) (x : User m) :
    Prop :=
  (preMark early x ∧ ∀ e ∈ t.dag.past d, Query.update x e ∉ t.log) ∨
  ∃ a : Wide.Slot q, a.val+1 ∈ t.dag.past d ∧ Query.update x (a.val+1) ∈ t.log ∧
    after P t x a ∧ (preMark early x ∨
      ∀ e ∈ t.dag.past d, ∀ u, Query.add u x e ∈ t.log → e < a.val+1)

theorem Peer.first (ok : Peer P early t d x) (actual : Truth t)
    (pos : 0 < d) (up : IsUpdate t.log d)
    (tag : Roster.source t.dag t.log d x = some none) : preMark early x := by
  rcases ok with ⟨start,_⟩ | ⟨a,mem,rot,_,use | later⟩
  · exact start
  · exact use
  exact ((actual.ground.cold d pos up x tag).2
    ⟨a.val+1,mem,Nat.succ_pos _,rot,later⟩).elim

theorem Peer.lower (ok : Peer P early t d x) (real : Learning.Replayed t) (actual : Truth t)
    (pos : 0 < d) (up : Query.update y d ∈ t.log) (ne : x ≠ y)
    (tag : Roster.source t.dag t.log d x = some (some (j.val+1))) :
    label (field P) t j = 1 := by
  obtain ⟨_,mem,rot,_,latest⟩ := actual.current d pos y x up ne _ tag
  rcases ok with ⟨_,none⟩ | ⟨a,seen,upd,old,_⟩
  · exact (none _ mem rot).elim
  have le := Nat.le_of_succ_le_succ (latest _ (Finset.mem_insert_of_mem seen) upd)
  exact (hit real.serial rot).mpr (old.later real.serial le)

def Delivered (P : Plan m q) (early : User m → Bool) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    (∀ y, Query.update y (i.val+1) ∈ t.log → after P t y i) ∧
    ∀ j : Wide.Slot q, j.val+1 ∈ t.dag.atEvent (i.val+1) →
      ∀ y, Query.update y (j.val+1) ∈ t.log → after P t y j →
        ∀ x, x ≠ y → Roster.active t.dag t.log (j.val+1) x = true →
          Peer P early t (j.val+1) x

theorem Delivered.sent (ok : Delivered P early t)
    (real : Learning.Replayed t) (actual : Truth t) : SentAfter (field P) early t := by
  intro i target
  obtain ⟨hi,fresh⟩ := ok i target
  obtain ⟨u,rot⟩ := target.2
  refine ⟨(hit real.serial rot).mpr (hi u rot),?_⟩
  intro j past mark y up x ne
  have peer := fresh j past y up ((hit real.serial up).mp mark) x ne
  have eq := Guard.source_eq (i := j) (j := j) real ⟨y,up⟩ le_rfl x
  constructor
  · intro tag
    have src := eq.trans tag
    exact (peer (active_of_source src)).first actual (Nat.succ_pos _) ⟨y,up⟩ src
  intro a lt tag
  have src := eq.trans tag
  rw [Guard.shorter real.serial (Nat.succ_pos _) lt.le]
  exact (peer (active_of_source src)).lower real actual (Nat.succ_pos _) up ne src

theorem before_snapshot (eq : t.log = pre ++ .compromise x l :: post)
    (ordered : t.log.Pairwise Opening.Earlier)
    (seen : j.val+1 ∈ l) (up : Query.update x (j.val+1) ∈ t.log) :
    throughRow j t.log <+: pre := by
  have h : t.log = (pre ++ [.compromise x l]) ++ post := by simp [eq]
  rw [h] at ordered up
  have mem := Check.earlier_in_prefix ordered (x := x) (l := l) (by simp) up
    (Nat.succ_pos _) seen
  have old : Query.update x (j.val+1) ∈ pre := by simpa using mem
  rw [eq,Learning.Journey.cut_before (s := j) _ ⟨_,old,rfl⟩]
  exact Pack.through_prefix _ _

theorem before_ready (real : Learning.Replayed t)
    (ordered : t.log.Pairwise Opening.Earlier)
    (eq : t.log = pre ++ .compromise x l :: post)
    (untouched : early x = true) (no : ready P x pre = false) :
    Empty (field P) (preMark early) t i x l := by
  refine ⟨not_not.mpr untouched,?_⟩
  intro j old
  have h := (hit real.serial old.2.2.2).mp old.2.1
  have sub := before_snapshot eq ordered old.2.2.1 old.2.2.2
  exact Bool.false_ne_true (no.symm.trans (ready_prefix sub h))

def Observed (P : Plan m q) (early : User m → Bool) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    ∀ pre post x l, t.log = pre ++ .compromise x l :: post →
      (early x = true ∧ ready P x pre = false) ∨
      (i.val+1 ∈ l ∧ (preMark early x → Timing.JoinsBefore t.dag t.log (i.val+1) l x))

theorem Observed.notified (ok : Observed P early t) (real : Learning.Replayed t)
    (ordered : t.log.Pairwise Opening.Earlier) : Notified (field P) early t := by
  intro i target x l leak
  obtain ⟨pre,post,eq⟩ := List.append_of_mem leak
  rcases ok i target pre post x l eq with ⟨off,none⟩ | ⟨seen,order⟩
  · exact .inl (before_ready real ordered eq off none)
  exact .inr ⟨order,.inl seen⟩

def Stages (P : Plan m q) (early : User m → Bool) (t : Trace m) : Prop :=
  Delivered P early t ∧ Observed P early t

theorem Stages.schedule (ok : Stages P early t) (real : Learning.Replayed t)
    (actual : Truth t) (ordered : t.log.Pairwise Opening.Earlier) :
    Schedule (field P) early t := ⟨ok.1.sent real actual,ok.2.notified real ordered⟩

theorem Stages.last {K : Suite} {Ω : Type} {n : Nat}
    (D : Data (User m) Ω K n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player K n m) (a : Nat)
    (ok : Stages P early (Public.visible ((D.derived f).game.run A k w ω))) :
    ∃ b, Between (field P) a (table q early) b
      (Private.Window.Last.front a (Public.visible ((D.derived f).game.run A k w ω))) :=
  Schedule.last D f k ω w A a (ok.schedule (Learning.Replayed.derived D f A k w ω.1 ω.2)
    (Truth.derived D f A k w ω) (Opening.chronology D f A k w ω))

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
