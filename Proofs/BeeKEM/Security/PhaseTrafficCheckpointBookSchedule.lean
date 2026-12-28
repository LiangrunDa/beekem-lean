module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookOptionsFamily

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

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

def SentAfter (F : Feature m q 2) (early : User m → Bool) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    label F t i = 1 ∧
    ∀ j : Wide.Slot q, j.val+1 ∈ t.dag.atEvent (i.val+1) → label F t j = 1 →
      ∀ x, Query.update x (j.val+1) ∈ t.log →
        Check.AtSend F early (throughRow j t.log) j x

def Notified (F : Feature m q 2) (early : User m → Bool) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    ∀ x l, Query.compromise x l ∈ t.log →
      Empty F (preMark early) t i x l ∨
      ((preMark early x → Timing.JoinsBefore t.dag t.log (i.val+1) l x) ∧
        (i.val+1 ∈ l ∨
          ((∃ e ∈ l, IsUpdate t.log e) ∧ Timing.Received t.dag t.log x l (i.val+1) ∧
           ∀ j, Before F t i x l j → j.val+1 ∈ t.dag.atEvent (i.val+1))))

structure Schedule (F : Feature m q 2) (early : User m → Bool) (t : Trace m) : Prop where
  sent : SentAfter F early t
  seen : Notified F early t

theorem Notified.reports (ok : Notified F early t) : Reports F (preMark early) t := by
  intro i hit x l leak
  rcases ok i hit x l leak with off | ⟨order,got | ⟨present,seen,old⟩⟩
  · exact .inl off
  · exact .inr (.inr (.of_late (Targets.checkpoint hit) got order le_rfl))
  exact .inr (.inl ⟨_,⟨Targets.checkpoint hit,present,seen⟩,order,old⟩)

theorem SentAfter.marked (ok : SentAfter F early t) (real : Learning.Replayed t)
    (hit : Targets (Common.all m) t.log i) (path : RosterDepends t.dag t.log i j) :
    label F t j = 1 := by
  induction path with
  | refl => exact (ok i hit).1
  | @tail a b path step ih =>
    have lt := step.lt
    obtain ⟨x,y,up,other,_,_,_,tag⟩ := step
    have post := (ok i hit).2 a (RosterDepends.in_view path) ih x up
    have same := Guard.source_eq (i := a) (j := a) real ⟨x,up⟩ le_rfl y
    have yes := (post y other).2 b lt (same.symm.trans tag)
    rw [Guard.shorter real.serial (Nat.succ_pos _) lt.le] at yes
    exact yes

theorem SentAfter.first (ok : SentAfter F early t) (real : Learning.Replayed t)
    (hit : Targets (Common.all m) t.log i) (need : RosterNeeds t.dag t.log i x) :
    preMark early x := by
  obtain ⟨j,path,⟨y,up,other,_⟩,tag⟩ := need
  have post := (ok i hit).2 j path.in_view (ok.marked real hit path) y up
  have same := Guard.source_eq (i := j) (j := j) real ⟨y,up⟩ le_rfl x
  exact (post x other).1 (same.symm.trans tag)

theorem Schedule.latest (ok : Schedule F early t) (real : Learning.Replayed t)
    (log : Timing.EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (last : Common.Interval.Latest (Common.all m) t.log i) :
    Between F k (table q early) i.succ t := by
  constructor
  · intro x use
    obtain ⟨a,hit,need⟩ := least_initial.mp use
    exact (pick_first i x).mpr (ok.sent.first real hit need)
  · intro j use
    obtain ⟨a,hit,path⟩ := least_row.mp use
    have le : j ≤ a := by
      rcases Finset.mem_insert.mp path.in_view with eq | prior
      · exact (Fin.ext (Nat.succ.inj eq)).le
      exact (show j < a from Nat.lt_of_succ_lt_succ (t.dag.ranked prior)).le
    exact (pick_row i j).mpr ((le.trans (last.last a hit)).eq_or_lt.imp_right
      fun lt ↦ ⟨lt,ok.sent.marked real hit path⟩)
  rw [pick]
  exact (ok.seen.reports.seen log.toActual last.hit).wallet log safe
    (Targets.checkpoint last.hit).1

theorem Schedule.fits (ok : Schedule F early t) (real : Learning.Replayed t)
    (log : Timing.EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) :
    ∃ b, Between F k (table q early) b t := by
  by_cases hit : ∃ i : Wide.Slot q, Targets (Common.all m) t.log i
  · obtain ⟨i,last⟩ := Common.Interval.exists_latest hit
    exact ⟨_,ok.latest real log safe last⟩
  refine ⟨0,of_valid ?_⟩
  change ValidMask (Common.all m) k t _
  rw [blank]
  exact Common.Interval.valid_of_empty hit

theorem posted_prefix (sub : w.log <+: t.log) (up : IsUpdate w.log (i.val+1)) :
    throughRow i w.log = throughRow i t.log := by
  obtain ⟨rest,eq⟩ := sub
  obtain ⟨x,hit⟩ := up
  rw [← eq,Learning.Journey.cut_before (s := i) rest ⟨_,hit,rfl⟩]

theorem same_event (old : Learning.Replayed w) (full : Learning.Replayed t)
    (sub : w.log <+: t.log) (up : IsUpdate w.log (i.val+1)) :
    w.dag.atEvent (i.val+1) = t.dag.atEvent (i.val+1) := by
  rw [DAG.atEvent,DAG.atEvent,old.decoded i _ (Nat.succ_pos _) le_rfl,
    full.decoded i _ (Nat.succ_pos _) le_rfl,posted_prefix sub up]

theorem target_later (sub : w.log <+: t.log) (hit : Targets (Common.all m) w.log i) :
    Targets (Common.all m) t.log i := by
  obtain ⟨⟨u,c,on,asked⟩,a,up⟩ := hit
  exact ⟨⟨u,c,on,sub.subset asked⟩,a,sub.subset up⟩

theorem before_later {l : View} (sub : w.log <+: t.log) (h : Before F w i x l j) :
    Before F t i x l j := by
  refine ⟨h.1,?_,h.2.2.1,sub.subset h.2.2.2⟩
  rw [Names.label,← posted_prefix (i := j) sub ⟨_,h.2.2.2⟩]
  exact h.2.1

theorem SentAfter.shorten (ok : SentAfter F early t)
    (old : Learning.Replayed w) (full : Learning.Replayed t)
    (sub : w.log <+: t.log) : SentAfter F early w := by
  intro i hit
  obtain ⟨target,ok⟩ := ok i (target_later sub hit)
  refine ⟨?_,?_⟩
  · rw [Names.label,posted_prefix sub hit.2]
    exact target
  intro j there marked x up
  rw [same_event old full sub hit.2] at there
  rw [Names.label,posted_prefix (i := j) sub ⟨x,up⟩] at marked
  rw [posted_prefix (i := j) sub ⟨x,up⟩]
  exact ok j there marked x (sub.subset up)

theorem Notified.shorten (ok : Notified F early t)
    (old : Learning.Replayed w) (full : Learning.Replayed t)
    (log : Timing.Actual t.dag t.log) (order : t.log.Pairwise Opening.Earlier)
    (sub : w.log <+: t.log) : Notified F early w := by
  intro i hit x l leak
  have event := same_event old full sub hit.2
  rcases ok i (target_later sub hit) x l (sub.subset leak) with ⟨off,no⟩ | ⟨joins,get⟩
  · exact .inl ⟨off,fun j h ↦ no j (before_later sub h)⟩
  refine .inr ⟨?_,get.imp_right ?_⟩
  · intro use a ha rot outside b hb u add
    rw [event] at outside
    exact joins use a ha (sub.subset rot) outside b hb u (sub.subset add)
  rintro ⟨⟨d,hd,y,sent⟩,seen,all⟩
  have pos := log.positive x _ (sub.subset leak) d hd
  have earlier : Query.update y d ∈ w.log := by
    obtain ⟨rest,eq⟩ := sub
    rw [← eq] at order sent
    exact Check.earlier_in_prefix order leak sent pos hd
  refine ⟨⟨d,hd,y,earlier⟩,?_,?_⟩
  · intro e he rot
    rw [event] at he
    exact seen _ he (sub.subset rot)
  intro j before
  rw [event]
  exact all j (before_later sub before)

theorem Schedule.shorten (ok : Schedule F early t)
    (old : Learning.Replayed w) (full : Learning.Replayed t)
    (log : Timing.Actual t.dag t.log) (order : t.log.Pairwise Opening.Earlier)
    (sub : w.log <+: t.log) : Schedule F early w :=
  ⟨ok.sent.shorten old full sub,ok.seen.shorten old full log order sub⟩

open Private.Window

theorem Schedule.last {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (a : Nat)
    (ok : Schedule F early (Public.visible ((D.derived f).game.run A k w ω))) :
    ∃ b, Between F a (table q early) b
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) := by
  let t := Public.visible ((D.derived f).game.run A k w ω)
  let B := Agreement.Observe.Windows.Only.player a A
  let v := Public.visible ((D.derived f).game.run B k w ω)
  have eq : v = Last.front a t := Last.front_eq D f k ω w A a
  have sub : v.log <+: t.log := by rw [eq]; exact Agreement.Observe.Windows.latest_pre a t.log
  have yes : BeePred v.dag a v.log := eq.symm ▸ Last.front_safe a t
  have real := Learning.Replayed.derived D f B k w ω.1 ω.2
  have prior := ok.shorten real (Learning.Replayed.derived D f A k w ω.1 ω.2)
    (Timing.actual_derived D k ω w A f) (Opening.chronology D f A k w ω) sub
  rw [← eq]
  exact prior.fits real (Truth.derived D f B k w ω).log yes

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
