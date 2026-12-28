module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCross
public import Proofs.BeeKEM.Security.GeneralSelectSpan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

variable {m q n k d : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i a b j : Wide.Slot q} {use : Common.Access m}
  {t : Transcript (User m)}

theorem First.of_joined (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (seen : ∃ o ∈ s, IsUpdate qs o) (need : RosterNeeds g qs i x) (once : JoinedFirst qs x) :
    First g qs k x s i := by
  obtain ⟨j,path,leaf⟩ := need
  obtain ⟨u,sent,_⟩ := leaf.1
  have atSender := once.in_order (log.past _ (Nat.succ_pos _) ⟨u,sent⟩)
  have zero : count g qs x j = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨o,mem,up⟩ := counter_pos.mp pos
    exact log.toActual.absent leaf.1 atSender o mem up
  have view := log.toActual.snapshot leak
  have all := (once.in_order view.pos).filter_eq view
  refine .inr ⟨seen,j,path,leaf,?_,zero.le.trans (Nat.zero_le _)⟩
  rw [Timing.rank,Scan.later_eq,all,counter_eq,Nat.sub_self]
  exact Nat.zero_le _

structure Spans (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View)
    (b : Wide.Slot q) (d : Nat) : Prop where
  point : Checkpoint qs d
  before : ∀ l ∈ g.atEvent (b.val+1), Query.update x l ∈ qs → l ∈ g.atEvent d
  received : Received g qs x s d

theorem Spans.of_seen (log : Actual g qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs d) (prior : b.val+1 ∈ g.atEvent d) (got : d ∈ s) :
    Spans g qs x s b d :=
  ⟨point,fun _ mem _ ↦ g.event_subset (g.event_closed _) prior mem,
    fun _ mem _ ↦ g.event_subset (log.closed _ _ leak) got mem⟩

theorem Edge.update (atCut : Edge g qs x s i a b) : IsUpdate qs (b.val+1) := by
  obtain ⟨_,u,_,_,_,up,_⟩ := atCut.step
  exact ⟨u,up⟩

theorem Edge.seen (atCut : Edge g qs x s i a b)
    (leaf : RosterNeeds g qs i x → ∃ o ∈ s, IsUpdate qs o) :
    ∃ o ∈ s, IsUpdate qs o := by
  rcases atCut.used with ⟨j,path,need⟩ | ⟨j,_,mem,up⟩
  · exact leaf ⟨j,(atCut.path.tail atCut.step).trans path,need⟩
  exact ⟨_,mem,x,up⟩

theorem Spans.interval (ok : Spans g qs x s b d) (log : EntryLog g qs)
    (leak : Query.compromise x s ∈ qs) (used : IsUpdate qs (b.val+1))
    (seen : ∃ o ∈ s, IsUpdate qs o) : Interval g qs k (count g qs x b) x s := by
  have left := log.toActual.event (Nat.succ_pos _) used
  have mid := log.toActual.event ok.point.2.1 ok.point.2.2
  have right := log.toActual.snapshot leak
  exact .inr ⟨seen,d,ok.point,(log.counter_le_iff left mid).mpr ok.before,
    (log.counter_le_iff mid right).mpr ok.received⟩

def Handoff (g : DAG) (qs : List (Query (User m))) (i : Wide.Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (RosterNeeds g qs i x → JoinedFirst qs x ∧ ∃ o ∈ s, IsUpdate qs o) ∧
    ∀ a b, Edge g qs x s i a b → ∃ d, Spans g qs x s b d

theorem Handoff.rule (ok : Handoff g qs i) (log : EntryLog g qs) : Rule g qs k i := by
  intro x s leak
  obtain ⟨leaf,boundary⟩ := ok x s leak
  refine ⟨?_,fun need ↦ First.of_joined log leak (leaf need).2 need (leaf need).1⟩
  intro a b edge
  obtain ⟨d,span⟩ := boundary a b edge
  exact span.interval log leak edge.update (edge.seen fun need ↦ (leaf need).2)

theorem Handoff.of_read
    (init : ∀ x s, Query.compromise x s ∈ qs → RosterNeeds g qs i x →
      JoinedFirst qs x ∧ ∃ o ∈ s, IsUpdate qs o)
    (read : ∀ x s, Query.compromise x s ∈ qs →
      ∀ a b, RosterDepends g qs i a → RosterRow g qs a b →
        Touches g qs x s b → counter qs s x < count g qs x a →
        count g qs x b ≤ counter qs s x → Asked qs (b.val+1)) :
    Handoff g qs i :=
  fun x s leak ↦ ⟨init x s leak,fun a b edge ↦
    (edge.unread (read x s leak a b edge.path edge.step edge.used edge.fresh edge.past)).elim⟩

variable {P : Suite} {Ω : Type}
  (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (d : Nat)

theorem actual :
    let t := entry (latest d ((D.derived f).game.run A k w ω).log)
    RealLog t.dag t.log := by
  have real := real_log_derived D k ω w (Only.player d A) f
  dsimp only at real
  rw [replay_derived,Only.log] at real
  exact real

theorem clear_latest
    (ok : Checked q use d (entry (latest d ((D.derived f).game.run A k w ω).log))) :
    Common.clear q use d (entry (latest d ((D.derived f).game.run A k w ω).log)) = true :=
  ok.clear (actual D f k ω w A d).toEntryLog (latest_safe _ _)

theorem by_time
    (ok : let t := entry (latest d ((D.derived f).game.run A k w ω).log)
          ∀ i : Wide.Slot q, Common.Targets use t.log i → Handoff t.dag t.log i) :
    Common.clear q use d (entry (latest d ((D.derived f).game.run A k w ω).log)) = true :=
  clear_latest D f k ω w A d fun i hit ↦ (ok i hit).rule (actual D f k ω w A d).toEntryLog

end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
