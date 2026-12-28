module

public import Proofs.BeeKEM.Security.GeneralTimingReentry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open Timing

variable {m q k r : Nat} {g : DAG} {qs front back : List (Query (User m))}
  {x : User m} {s : View} {i j : Slot q}

namespace Timing

def HasRotation (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ front x s back, qs = front ++ Query.compromise x s :: back →
    RosterNeeds g qs i x → ∃ j, Query.update x j ∈ front ∧ Scan.lastAdd qs s x < j

def OnReentry (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  1 < k → ∀ front x s back, qs = front ++ Query.compromise x s :: back →
    RosterNeeds g qs i x → Scan.lastSelected (rosterLeast g qs i) qs x s = Scan.lastAdd qs s x →
    Rejoined g qs x s → PendingLeaf g qs x s →
    ((∃ d ∈ g.atEvent (i.val+1), Checkpoint qs d ∧ AtReceiver g qs x s front d) ∨
      ∃ e, Subsequent g qs x s back (i.val+1) e ∧
        ∃ j, RosterInitial g qs j x ∧ AtSender g qs i j x e) →
    k ≤ Scan.sentAfter front x (Scan.lastAdd qs s x)

def OnOldUse (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ front x s back, qs = front ++ Query.compromise x s :: back →
    ∀ e, Subsequent g qs x s back (i.val+1) e →
    ∀ j, OldUse g qs i j x s e →
      let r := Scan.lastSelected (rosterLeast g qs i) qs x s
      (1 < k → RosterInitial g qs j x → r = Scan.lastAdd qs s x →
        Rejoined g qs x s → PendingLeaf g qs x s → k ≤ Scan.sentAfter front x r) ∧
      ∀ l, RosterRow g qs j l → l.val+1 ∈ s → Query.update x (l.val+1) ∈ qs →
        r = l.val+1 → PastAll g qs s r → PendingRow g qs x s r →
          k ≤ Scan.issuedAfter qs s x r

structure Duties (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop where
  first : HasRotation g qs i
  reentry : OnReentry g qs k i
  old : OnOldUse g qs k i

theorem duties_of_wallet (log : RealLog g qs) (pos : 0 < k)
    (ok : (rosterLeast g qs i).OutsideWallet qs k) : Duties g qs k i := by
  constructor
  · intro left b v right split need
    obtain ⟨cut, atStep⟩ := log.time _ _ _ _ split
    have atLeak : AtLeak g qs b v left right cut := ⟨atStep, split⟩
    exact atLeak.initial_need log.toActual pos ok (rosterLeast_initial.mpr need)
  · intro _ left b v right split need _ _ _ _
    obtain ⟨cut, atStep⟩ := log.time _ _ _ _ split
    have atLeak : AtLeak g qs b v left right cut := ⟨atStep, split⟩
    rw [← atLeak.sent_after log.toActual]
    exact (ok b v atLeak.leak).1 (rosterLeast_initial.mpr need)
  · intro left b v right split e _ j use
    obtain ⟨cut, atStep⟩ := log.time _ _ _ _ split
    have atLeak : AtLeak g qs b v left right cut := ⟨atStep, split⟩
    obtain ⟨init, rows⟩ := ok b v atLeak.leak
    constructor
    · intro _ need eq _ _
      rw [eq, ← atLeak.sent_after log.toActual]
      exact init (rosterLeast_initial.mpr ⟨j, use.path, need⟩)
    · intro l edge seen up eq _ _
      rw [eq]
      exact rows l (rosterLeast_row.mpr (use.path.tail edge)) seen up

theorem Duties.wallet (duty : Duties g qs k i) (log : RealLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1)) :
    (rosterLeast g qs i).OutsideWallet qs k := by
  apply (lastReview_iff log.toEntryLog safe).mp
  intro b v leak _
  obtain ⟨left, right, _, atLeak⟩ := log.time.locate leak
  constructor
  · intro mark eq
    have need := rosterLeast_initial.mp mark
    obtain ⟨a, up, late⟩ := duty.first _ _ _ _ atLeak.split need
    have active := atLeak.owned a up ((Nat.zero_le _).trans_lt late)
    refine ⟨⟨a, active, b, atLeak.update_iff.mpr (.inl up)⟩, ?_⟩
    intro changed pending
    rw [eq, Scan.after_adds, atLeak.sent_after log.toActual]
    by_cases large : 1 < k
    · have reenter := duty.reentry large _ _ _ _ atLeak.split need eq changed pending
      rcases atLeak.pending_initial_cases log point need pending with receiver |
          ⟨e, future, j, init, sender | earlier⟩
      · exact reenter (.inl receiver)
      · exact reenter (.inr ⟨e, future, j, init, sender⟩)
      · have past := (duty.old _ _ _ _ atLeak.split e future j earlier).1
          large init eq changed pending
        rwa [eq] at past
    · exact (le_of_not_gt large).trans (Scan.sentAfter_pos.mpr ⟨a, up, late⟩)
  · intro l mark seen up eq prior pending
    obtain ⟨e, future, j, earlier, edge⟩ := atLeak.pending_row_cases log point
      (rosterLeast_row.mp mark) seen up pending
    have check := (duty.old _ _ _ _ atLeak.split e future j earlier).2 l edge seen up eq
    rw [eq] at check ⊢
    exact check prior pending

theorem duties_iff (log : RealLog g qs) (safe : BeePred g k qs) (pos : 0 < k)
    (point : Checkpoint qs (i.val+1)) :
    Duties g qs k i ↔ (rosterLeast g qs i).OutsideWallet qs k :=
  ⟨fun h ↦ h.wallet log safe point, duties_of_wallet log pos⟩

end Timing

theorem Lottery.clear_iff_duties {t : Transcript (User m)} (log : RealLog t.dag t.log)
    (pos : 0 < k) :
    Lottery.clear q k t = true ↔
      ∀ i : Slot q, Screen.Accept k i.val t → Duties t.dag t.log k i := by
  rw [Lottery.clear_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro score
  exact (duties_iff log score.1.1 pos ⟨score.2.1, Nat.succ_pos _, score.2.2⟩).symm

end Proofs.BeeKEM.Security.Live.Wide.Select
