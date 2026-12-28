module

public import Proofs.BeeKEM.Security.GeneralTimingPublished

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open Timing

variable {m q k r d e : Nat} {M : Mask m q} {g : DAG} {qs front back : List (Query (User m))}
  {x : User m} {s : View} {i : Slot q}

namespace Scan

def ownedBefore (front : List (Query (User m))) (x : User m) : View :=
  (updateIds front).filter fun j ↦ 0 < j ∧ (x,j) ∈ updates front

theorem mem_ownedBefore : e ∈ ownedBefore front x ↔ 0 < e ∧ Query.update x e ∈ front := by
  rw [ownedBefore, Finset.mem_filter, mem_updateIds, mem_updates]
  exact ⟨And.right, fun h ↦ ⟨⟨x, h.2⟩, h⟩⟩

def sentAfter (front : List (Query (User m))) (x : User m) (e : Nat) : Nat :=
  ((ownedBefore front x).filter (e < ·)).card

theorem sentAfter_pos : 0 < sentAfter front x d ↔ ∃ j, Query.update x j ∈ front ∧ d < j := by
  rw [sentAfter, Finset.card_pos]
  constructor
  · rintro ⟨j, mem⟩
    obtain ⟨up, after⟩ := Finset.mem_filter.mp mem
    exact ⟨j, (mem_ownedBefore.mp up).2, after⟩
  · rintro ⟨j, up, after⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨mem_ownedBefore.mpr
      ⟨(Nat.zero_le _).trans_lt after, up⟩, after⟩⟩

end Scan

namespace Timing.AtLeak

variable (atLeak : AtLeak g qs x s front back r)

include atLeak

theorem own_set (log : Actual g qs) :
    Security.rotations qs s x = Scan.ownedBefore front x := by
  ext j
  rw [mem_rotations, Scan.mem_ownedBefore]
  constructor
  · rintro ⟨seen, up⟩
    have pos := log.positive x s atLeak.leak _ seen
    exact ⟨pos, (atLeak.sent_iff pos up).mpr (atLeak.inside j seen)⟩
  · rintro ⟨pos, up⟩
    exact ⟨atLeak.owned j up pos, atLeak.update_iff.mpr (.inl up)⟩

theorem sent_after (log : Actual g qs) (d : Nat) :
    Scan.later qs s x d = Scan.sentAfter front x d := by
  rw [Scan.later_eq, atLeak.own_set log, Scan.sentAfter]

theorem issued_after (log : Actual g qs) (d : Nat) :
    Scan.issuedAfter qs s x d =
      (((Scan.added qs s x) ∪ Scan.ownedBefore front x).filter (d < ·)).card := by
  rw [← atLeak.own_set log]
  have eq : Scan.personalEvents qs s x = Scan.added qs s x ∪ Security.rotations qs s x := by
    ext j
    rw [Scan.mem_personalEvents, Finset.mem_union, Scan.mem_added, mem_rotations, and_or_left]
  rw [Scan.issuedAfter, eq]

theorem initial_need (log : Actual g qs) (pos : 0 < k) (ok : M.OutsideWallet qs k)
    (mark : M.initial x = true) :
    ∃ j, Query.update x j ∈ front ∧ Scan.lastAdd qs s x < j := by
  have enough := (ok x s atLeak.leak).1 mark
  rw [atLeak.sent_after log] at enough
  exact Scan.sentAfter_pos.mp (pos.trans_le enough)

theorem published_cover (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs d) (before : d < r)
    (mem : e ∈ g.atEvent d) (up : Query.update x e ∈ qs) :
    k ≤ Scan.sentAfter front x e := by
  have seen := atLeak.viewed log.toActual point before e mem up
  have observed := witness_of_not_early (x := x) point.1
    (fun early ↦ atLeak.settled before (early.first log safe point atLeak.leak ⟨_, seen, x, up⟩))
  rw [← atLeak.sent_after log.toActual, Scan.later_eq]
  exact observed.row_count log.toActual safe atLeak.leak seen up mem

theorem published_initial_of_rotation (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs d) (before : d < r)
    (mem : e ∈ g.atEvent d) (up : Query.update x e ∈ qs)
    (order : Scan.lastAdd qs s x ≤ e) :
    k ≤ Scan.later qs s x (Scan.lastAdd qs s x) := by
  rw [← Scan.after_adds]
  exact (atLeak.published_rotation log safe point before mem up).2.trans
    (Scan.issuedAfter_antitone order)

end Timing.AtLeak

namespace Lottery

theorem initial_need {t : Transcript (User m)} (time : Timeline t.dag t.log)
    (log : Actual t.dag t.log) (pos : 0 < k)
    (ok : clear q k t = true) (score : Screen.Accept k i.val t)
    (need : RosterNeeds t.dag t.log i x)
    (split : t.log = front ++ Query.compromise x s :: back) :
    ∃ j, Query.update x j ∈ front ∧ Scan.lastAdd t.log s x < j := by
  obtain ⟨cut, event⟩ := time front x s back split
  have atLeak : AtLeak t.dag t.log x s front back cut := ⟨event, split⟩
  exact atLeak.initial_need log pos ((clear_iff t).mp ok i score) (rosterLeast_initial.mpr need)

end Lottery

end Proofs.BeeKEM.Security.Live.Wide.Select
