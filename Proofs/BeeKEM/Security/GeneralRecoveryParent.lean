module

public import Proofs.BeeKEM.Security.GeneralRecoveryPosts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k e : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i j l : Slot q}

theorem Recovery.missed (h : Recovery g qs x s e) (log : Actual g qs)
    (edge : RosterRow g qs j l) (seen : l.val+1 ∈ s)
    (up : Query.update x (l.val+1) ∈ qs) : e ∉ g.atEvent (j.val+1) := by
  have late := g.ranked (h.2.2 _ seen ⟨x, up⟩)
  exact fun mem ↦ late.not_ge ((log.latest edge.required up).2 e mem h.2.1)

theorem PendingRow.parent (pending : PendingRow g qs x s (l.val+1)) (log : Actual g qs)
    (point : Checkpoint qs (i.val+1)) (path : RosterDepends g qs i l)
    (seen : l.val+1 ∈ s) (up : Query.update x (l.val+1) ∈ qs) :
    ∃ e, firstRecovery g qs x s = some e ∧ e ∈ g.atEvent (i.val+1) ∧
      ∃ j, RosterDepends g qs i j ∧ RosterRow g qs j l ∧
        ¬ Asked qs (j.val+1) ∧ e ∉ g.atEvent (j.val+1) := by
  obtain ⟨a, found, mem⟩ := pending _ point path.in_view
  have h := firstRecovery_spec found
  refine ⟨a, found, mem, ?_⟩
  rcases path.cases_tail with eq | ⟨b, prev, edge⟩
  · subst l
    exact (g.not_past _ (before_of_before_at (h.2.2 _ seen ⟨x, up⟩) mem)).elim
  · have missed := h.missed log edge seen up
    refine ⟨b, prev, edge, ?_, missed⟩
    intro asked
    obtain ⟨author, sent, _⟩ := Direct.row_owner log edge.required up
    obtain ⟨z, fresh, received⟩ := pending (b.val+1)
      ⟨asked, Nat.succ_pos _, author, sent⟩ (Finset.mem_insert_of_mem edge.before)
    exact missed (Option.some.inj (fresh.symm.trans found) ▸ received)

def Review (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → 0 < k →
    (RosterNeeds g qs i x → (∃ o ∈ s, IsUpdate qs o) ∧
      (PendingLeaf g qs x s → k ≤ Scan.later qs s x (Scan.lastAdd qs s x))) ∧
    ∀ e, firstRecovery g qs x s = some e → e ∈ g.atEvent (i.val+1) →
      ∀ j, RosterDepends g qs i j → ¬ Asked qs (j.val+1) → e ∉ g.atEvent (j.val+1) →
        ∀ l, RosterRow g qs j l → l.val+1 ∈ s → Query.update x (l.val+1) ∈ qs →
          PendingRow g qs x s (l.val+1) → k ≤ Scan.issuedAfter qs s x (l.val+1)

theorem Review.remaining (ok : Review g qs k i) (log : Actual g qs)
    (point : Checkpoint qs (i.val+1)) : Remaining (rosterLeast g qs i) g qs k := by
  intro b v leak pos
  obtain ⟨init, rows⟩ := ok b v leak pos
  refine ⟨fun marked ↦ init (rosterLeast_initial.mp marked), ?_⟩
  intro a selected seen up pending
  obtain ⟨e, found, mem, j, path, edge, unasked, missed⟩ :=
    pending.parent log point (rosterLeast_row.mp selected) seen up
  exact rows e found mem j path unasked missed a edge seen up pending

theorem review_of_wallet (ok : (rosterLeast g qs i).OutsideWallet qs k) : Review g qs k i := by
  intro b v leak pos
  obtain ⟨init, rows⟩ := remaining_of_wallet (g := g) ok b v leak pos
  exact ⟨fun need ↦ init (rosterLeast_initial.mpr need), fun _ _ _ _ path _ _ l edge ↦
    rows l (rosterLeast_row.mpr (path.tail edge))⟩

theorem review_iff (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) : Review g qs k i ↔ Scan.walletClear g qs k i = true := by
  rw [Scan.walletClear, Scan.outsideWallet_iff]
  exact ⟨fun h ↦ (h.remaining log.toActual point).wallet log safe, review_of_wallet⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
