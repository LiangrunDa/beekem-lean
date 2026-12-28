module

public import Proofs.BeeKEM.Security.GeneralRecoveryScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k e : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i j l : Slot q}

def InUse (g : DAG) (qs : List (Query (User m))) (j : Slot q) (x : User m) : Prop :=
  Roster.active g qs (j.val+1) x = true ∧
    ∃ a, Query.update a (j.val+1) ∈ qs ∧ x ≠ a

theorem active_of_source {address : Option Nat}
    (found : Roster.source g qs (j.val+1) x = some address) :
    Roster.active g qs (j.val+1) x = true := by
  rw [Roster.source] at found
  rw [Roster.active]
  cases eq : Roster.stamp g qs (j.val+1) x <;> simp [eq] at found ⊢

theorem inUse_of_initial (need : RosterInitial g qs j x) : InUse g qs j x := by
  obtain ⟨⟨a, sent, ne, _⟩, reg⟩ := need
  exact ⟨active_of_source reg, a, sent, ne⟩

theorem inUse_of_row (log : Actual g qs) (edge : RosterRow g qs j l)
    (up : Query.update x (l.val+1) ∈ qs) : InUse g qs j x := by
  obtain ⟨a, b, sent, ne, _, rot, _, reg⟩ := edge
  obtain rfl := log.unique _ (Nat.succ_pos _) x b up rot
  exact ⟨active_of_source reg, a, sent, ne⟩

def Relayed (g : DAG) (qs : List (Query (User m))) (i : Slot q) (x : User m) (e : Nat) : Prop :=
  ∀ j, RosterDepends g qs i j → ¬ Asked qs (j.val+1) → InUse g qs j x →
    e ∈ g.atEvent (j.val+1)

def BeforeRecovery (g : DAG) (qs : List (Query (User m))) (j : Slot q)
    (x : User m) (e : Nat) : Prop :=
  ∀ r ∈ g.past (j.val+1), ∀ a, Query.add a x r ∈ qs → r < e

theorem BeforeRecovery.missed (before : BeforeRecovery g qs j x e) (log : Actual g qs)
    (need : RosterInitial g qs j x) (fresh : Recovery g qs x s e) :
    e ∉ g.atEvent (j.val+1) := by
  obtain ⟨⟨a, sent, ne, _, stale⟩, _⟩ := need
  intro mem
  rcases Finset.mem_insert.mp mem with eq | prior
  · subst e
    exact ne (log.unique _ (Nat.succ_pos _) x a fresh.2.1 sent)
  · exact stale ⟨e, prior, fresh.1, fresh.2.1, before⟩

def EarlyEntries (g : DAG) (qs : List (Query (User m))) (i : Slot q)
    (x : User m) (s : View) : Prop :=
  (∃ o ∈ s, IsUpdate qs o) ∧ JoinsBefore g qs (i.val+1) s x ∧
    ∀ e, firstRecovery g qs x s = some e → e ∈ g.atEvent (i.val+1) →
      ∃ j, RosterDepends g qs i j ∧ RosterInitial g qs j x ∧
        (Asked qs (j.val+1) → JoinsBefore g qs (j.val+1) s x) ∧
        BeforeRecovery g qs j x e

def Delivery (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (RosterNeeds g qs i x → EarlyEntries g qs i x s) ∧
    ∀ e, firstRecovery g qs x s = some e → e ∈ g.atEvent (i.val+1) → Relayed g qs i x e

theorem EarlyEntries.settled (order : EarlyEntries g qs i x s) (log : Actual g qs)
    (point : Checkpoint qs (i.val+1))
    (forward : ∀ e, firstRecovery g qs x s = some e → e ∈ g.atEvent (i.val+1) →
      Relayed g qs i x e) : ¬ PendingLeaf g qs x s := by
  intro pending
  obtain ⟨e, found, mem⟩ := pending _ point order.2.1
  obtain ⟨b, path, need, timely, before⟩ := order.2.2 e found mem
  apply before.missed log need (firstRecovery_spec found)
  have active := inUse_of_initial need
  by_cases asked : Asked qs (b.val+1)
  · obtain ⟨a, sent, _⟩ := active.2
    obtain ⟨j, earliest, here⟩ := pending (b.val+1) ⟨asked, Nat.succ_pos _, a, sent⟩ (timely asked)
    exact Option.some.inj (earliest.symm.trans found) ▸ here
  · exact forward _ found mem b path asked active

theorem Delivery.review (h : Delivery g qs i) (log : Actual g qs)
    (point : Checkpoint qs (i.val+1)) : Review g qs k i := by
  intro b v leak _
  obtain ⟨first, next⟩ := h b v leak
  refine ⟨fun need ↦ ⟨(first need).1,
    fun pending ↦ ((first need).settled log point next pending).elim⟩, ?_⟩
  intro u found mem j path unasked missed l edge _ up _
  exact (missed (next u found mem j path unasked (inUse_of_row log edge up))).elim

theorem Delivery.clear (h : Delivery g qs i) (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) : Scan.walletClear g qs k i = true :=
  (review_iff log safe point).mp (h.review log.toActual point)

theorem Delivery.uniform (h : Delivery g qs i) (log : EntryLog g qs)
    (point : Checkpoint qs (i.val+1)) : Scan.uniformClear g qs i = true :=
  Scan.uniformClear_iff.mpr fun _ safe ↦ h.clear log safe point

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
