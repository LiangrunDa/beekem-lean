module

public import Proofs.BeeKEM.Security.GeneralWalletUniform

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m k c e d j : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View}

def Recovery (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (e : Nat) : Prop :=
  0 < e ∧ Query.update x e ∈ qs ∧ ∀ j ∈ s, IsUpdate qs j → j ∈ g.past e

def recoveryOps (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) : View :=
  (Scan.updateIds qs).filter fun i ↦ 0 < i ∧ (x,i) ∈ Scan.updates qs ∧
    ∀ j ∈ s, j ∈ Scan.updateIds qs → j ∈ g.past i

theorem mem_recoveryOps : e ∈ recoveryOps g qs x s ↔ Recovery g qs x s e := by
  simp only [recoveryOps, Finset.mem_filter, Scan.mem_updates, Scan.mem_updateIds, Recovery]
  exact ⟨And.right, fun h ↦ ⟨⟨x, h.2.1⟩, h⟩⟩

def firstRecovery (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) : Option Nat :=
  let events := recoveryOps g qs x s
  if used : events.Nonempty then some (events.min' used) else none

theorem Recovery.unseen (h : Recovery g qs x s e) : e ∉ s :=
  fun seen ↦ g.not_past e (h.2.2 e seen ⟨x, h.2.1⟩)

theorem Recovery.earlier (h : Recovery g qs x s e) (mem : e ∈ g.atEvent d) :
    Early g qs d s :=
  fun j hj up ↦ before_of_before_at (h.2.2 j hj up) mem

theorem firstRecovery_spec (eq : firstRecovery g qs x s = some e) : Recovery g qs x s e := by
  simp only [firstRecovery] at eq
  split at eq
  · obtain rfl := Option.some.inj eq
    exact mem_recoveryOps.mp (Finset.min'_mem _ _)
  · contradiction

theorem Recovery.first (h : Recovery g qs x s d) (log : EntryLog g qs) :
    ∃ e, firstRecovery g qs x s = some e ∧ e ∈ g.atEvent d := by
  let events := recoveryOps g qs x s
  have mem := mem_recoveryOps.mpr h
  have has : events.Nonempty := ⟨d, mem⟩
  have early := mem_recoveryOps.mp (events.min'_mem has)
  refine ⟨events.min' has, ?_, ?_⟩
  · simp only [firstRecovery]
    rw [dite_eq_left has]
  · exact log.prefix (log.toActual.event h.1 ⟨x, h.2.1⟩) (Finset.mem_insert_self ..) h.2.1
      early.1 early.2.1 (events.min'_le _ mem)

theorem Early.common (early : Early g qs d s) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs d)
    (leak : Query.compromise x s ∈ qs) (seen : ∃ o ∈ s, IsUpdate qs o) :
    ∃ e ∈ g.atEvent d, Recovery g qs x s e ∧ Archive.LastRotation g qs d x e := by
  have positive := log.toActual.event point.2.1 point.2.2
  obtain ⟨l, mem, up, _⟩ := early.recovery safe point.1 leak seen
  obtain ⟨i, rot, last⟩ := latest_exists g (counter_pos.mpr ⟨l, mem, up⟩)
  refine ⟨i, last.1, ⟨positive.pos i last.1, rot, ?_⟩, last⟩
  intro j hj update
  obtain ⟨o, ho, prior⟩ := ctou_covers (g := g) hj update
  obtain ⟨a, n, request⟩ := point.1
  have old := early _ (ctou_seen ho).1 (ctou_seen ho).2
  obtain ⟨u, hu, before, localEvent⟩ := (safe.classify request leak ho).2.1.mp old
  have precedes := log.prefix (log.toActual.event (positive.pos i last.1) ⟨x, rot⟩)
    (Finset.mem_insert_self ..) rot (positive.pos u localEvent) hu (last.2 u localEvent hu)
  exact before_of_before_at (before_of_at_before prior before) precedes

theorem Early.first (early : Early g qs d s) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs d)
    (leak : Query.compromise x s ∈ qs) (seen : ∃ o ∈ s, IsUpdate qs o) :
    ∃ e, firstRecovery g qs x s = some e ∧ e ∈ g.atEvent d := by
  obtain ⟨j, mem, recovery, _⟩ := early.common log safe point leak seen
  obtain ⟨l, first, before⟩ := recovery.first log
  exact ⟨l, first, g.event_subset (g.event_closed _) mem before⟩

theorem early_iff_first (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs d) (leak : Query.compromise x s ∈ qs)
    (seen : ∃ o ∈ s, IsUpdate qs o) :
    Early g qs d s ↔ ∃ e, firstRecovery g qs x s = some e ∧ e ∈ g.atEvent d :=
  ⟨fun h ↦ h.first log safe point leak seen,
    fun ⟨_, found, mem⟩ ↦ (firstRecovery_spec found).earlier mem⟩

theorem early_iff_received (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs d) (leak : Query.compromise x s ∈ qs)
    (seen : ∃ o ∈ s, IsUpdate qs o) (found : firstRecovery g qs x s = some e) :
    Early g qs d s ↔ e ∈ g.atEvent d := by
  rw [early_iff_first log safe point leak seen, found]
  simp

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
