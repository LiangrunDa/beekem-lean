module

public import Proofs.BeeKEM.Security.GeneralRecoveryFirst

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k d j : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {M : Mask m q} {i : Slot q}

def Restored (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (d : Nat) : Prop :=
  ∃ e, firstRecovery g qs x s = some e ∧ e ∈ g.atEvent d

def PendingLeaf (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) : Prop :=
  ∀ d, Checkpoint qs d → JoinsBefore g qs d s x → Restored g qs x s d

def PendingRow (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (j : Nat) : Prop :=
  ∀ d, Checkpoint qs d → j ∈ g.atEvent d → Restored g qs x s d

def Remaining (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (k : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → 0 < k →
    (M.initial x = true → (∃ o ∈ s, IsUpdate qs o) ∧
      (PendingLeaf g qs x s → k ≤ Scan.later qs s x (Scan.lastAdd qs s x))) ∧
    ∀ j, M.row j = true → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs →
      PendingRow g qs x s (j.val+1) → k ≤ Scan.issuedAfter qs s x (j.val+1)

theorem Restored.early (h : Restored g qs x s d) : Early g qs d s := by
  obtain ⟨_, found, mem⟩ := h
  exact (firstRecovery_spec found).earlier mem

theorem seen_of_later (pos : 0 < k) (many : k ≤ Scan.later qs s x j) :
    ∃ o ∈ s, IsUpdate qs o := by
  rw [Scan.later_eq] at many
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (pos.trans_le many)
  obtain ⟨seen, up⟩ := mem_rotations.mp (Finset.mem_filter.mp ho).1
  exact ⟨o, seen, x, up⟩

theorem covered_leaf (log : EntryLog g qs) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) (seen : ∃ o ∈ s, IsUpdate qs o)
    (point : Checkpoint qs d) (joins : JoinsBefore g qs d s x)
    (before : ¬ Restored g qs x s d) : k ≤ Scan.later qs s x (Scan.lastAdd qs s x) := by
  have late : ¬ Early g qs d s := fun h ↦ before (h.first log safe point leak seen)
  rw [Scan.later_eq]
  exact (witness_of_not_early point.1 late).leaf_count log.toActual safe leak joins

theorem covered_row (log : EntryLog g qs) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) (seen : j ∈ s) (up : Query.update x j ∈ qs)
    (point : Checkpoint qs d) (old : j ∈ g.atEvent d)
    (before : ¬ Restored g qs x s d) : k ≤ Scan.issuedAfter qs s x j := by
  have late : ¬ Early g qs d s :=
    fun h ↦ before (h.first log safe point leak ⟨j, seen, x, up⟩)
  refine le_trans ?_ Scan.later_le
  rw [Scan.later_eq]
  exact (witness_of_not_early point.1 late).row_count log.toActual safe leak seen up old

theorem Remaining.wallet (h : Remaining M g qs k) (log : EntryLog g qs)
    (safe : BeePred g k qs) : M.OutsideWallet qs k := by
  intro b v leak
  by_cases pos : 0 < k
  · obtain ⟨init, row⟩ := h b v leak pos
    constructor
    · intro marked
      obtain ⟨seen, check⟩ := init marked
      by_cases pending : PendingLeaf g qs b v
      · exact check pending
      unfold PendingLeaf at pending
      push Not at pending
      obtain ⟨c, point, joins, before⟩ := pending
      exact covered_leaf log safe leak seen point joins before
    · intro l marked seen up
      by_cases pending : PendingRow g qs b v (l.val+1)
      · exact row _ marked seen up pending
      unfold PendingRow at pending
      push Not at pending
      obtain ⟨c, point, old, before⟩ := pending
      exact covered_row log safe leak seen up point old before
  · obtain rfl := Nat.eq_zero_of_not_pos pos
    exact ⟨fun _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ Nat.zero_le _⟩

theorem remaining_of_wallet (ok : M.OutsideWallet qs k) : Remaining M g qs k := by
  intro b v leak pos
  obtain ⟨init, row⟩ := ok b v leak
  exact ⟨fun marked ↦ ⟨seen_of_later pos (init marked), fun _ ↦ init marked⟩,
    fun l marked seen up _ ↦ row l marked seen up⟩

theorem remaining_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    Remaining M g qs k ↔ M.OutsideWallet qs k :=
  ⟨fun h ↦ h.wallet log safe, remaining_of_wallet⟩

theorem remaining_clear (log : EntryLog g qs) (safe : BeePred g k qs) :
    Remaining (rosterLeast g qs i) g qs k ↔ Scan.walletClear g qs k i = true := by
  rw [remaining_iff log safe, Scan.walletClear, Scan.outsideWallet_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
