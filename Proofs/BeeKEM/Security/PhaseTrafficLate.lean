module

public import Proofs.BeeKEM.Security.PhaseTrafficWallet
public import Proofs.BeeKEM.Security.CommonIntervalTiming

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

variable {pre post : List (Query (User m))} {r : Nat}

def Snapshot (qs : List (Query (User m))) (x : User m) (s : View) : Prop :=
  ((∃ o ∈ s, IsUpdate qs o) ∧ InOrder qs s x) ∨ Through qs s (Scan.lastAdd qs s x)

theorem Snapshot.of_joined (log : Actual g qs) (leak : Query.compromise x s ∈ qs)
    (entered : JoinedFirst qs x) (seen : ∃ o ∈ s, IsUpdate qs o) : Snapshot qs x s :=
  .inl ⟨seen, entered.in_order (log.positive _ _ leak)⟩

theorem Snapshot.admit (ok : Snapshot qs x s) (point : Checkpoint qs d)
    (before : Received g qs x s d) : Admission g qs d x s := by
  rcases ok with ⟨seen, order⟩ | through
  · exact .of_received point before seen (order.before _ _)
  · exact .inr through

def EarlierOwn (g : DAG) (qs : List (Query (User m))) (d : Nat) : Prop :=
  ∀ pre x s post, qs = pre ++ Query.compromise x s :: post →
    (Participant g qs d x → Snapshot qs x s) ∧
      (Checkpoint post d → ∀ e ∈ g.atEvent d, 0 < e → Query.update x e ∉ post)

theorem EarlierOwn.rule (ok : EarlierOwn g qs d) (log : RealLog g qs)
    (point : Checkpoint qs d) : Rule g qs d := by
  intro u v leak
  obtain ⟨left, right, _, moment⟩ := log.time.locate leak
  obtain ⟨seen, absent⟩ := ok _ _ _ _ moment.split
  have before : Received g qs u v d := by
    apply (moment.received_iff log.toEntryLog (log.toActual.event point.2.1 point.2.2)).mpr
    rintro ⟨e, first, mem⟩
    have future := moment.subsequent point first mem
    exact absent ⟨future.challenge, point.2.1, future.operation⟩ e mem future.positive future.sent
  exact ⟨fun h ↦ (seen h).admit point before, .of_received before⟩

def EarlierNumber (x : User m) (post : List (Query (User m))) : Prop :=
  ∀ d, Checkpoint post d → ∀ e, 0 < e → Query.update x e ∈ post → d < e

def Late (qs : List (Query (User m))) : Prop :=
  ∀ pre x s post, qs = pre ++ Query.compromise x s :: post →
    Snapshot qs x s ∧ EarlierNumber x post

theorem EarlierNumber.retire (retired : ∀ e, 0 < e → Query.update x e ∉ post) :
    EarlierNumber x post :=
  fun _ _ e pos up ↦ (retired e pos up).elim

theorem EarlierNumber.closed (done : ∀ d, ¬ Checkpoint post d) : EarlierNumber x post :=
  fun _ point ↦ (done _ point).elim

theorem Late.earlier (ok : Late qs) (g : DAG) (d : Nat) : EarlierOwn g qs d := by
  intro left u v right split
  obtain ⟨seen, order⟩ := ok _ _ _ _ split
  refine ⟨fun _ ↦ seen, ?_⟩
  intro point e mem pos rot
  have le := (Finset.mem_insert.mp mem).elim Eq.le (fun prior ↦ (g.ranked prior).le)
  exact le.not_gt (order _ point e pos rot)

def Scheduled (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ d, Checkpoint qs d → Rule g qs d

theorem Late.scheduled (ok : Late qs) (log : RealLog g qs) : Scheduled g qs :=
  fun d point ↦ (ok.earlier g d).rule log point

theorem Scheduled.common (ok : Scheduled t.dag t.log) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (q : Nat) (use : Common.Access m) :
    Common.clear q use k t = true :=
  Common.clear_iff_each.mpr fun _ hit ↦
    Scan.outsideWallet_iff.mpr ((ok _ (Common.Targets.checkpoint hit)).wallet log safe
      (Common.Targets.checkpoint hit))

theorem Scheduled.lottery (ok : Scheduled t.dag t.log) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (q : Nat) : Lottery.clear q k t = true := by
  rw [Lottery.clear_iff]
  intro l score
  have point : Checkpoint t.log (l.val+1) := ⟨score.2.1,Nat.succ_pos _,score.2.2⟩
  exact (ok _ point).wallet log safe point

end Traffic
end Proofs.BeeKEM.Security.Live.Phase
