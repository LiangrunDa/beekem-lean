module

public import Proofs.BeeKEM.Security.GeneralRecoveryParent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Scan

open Timing

variable {m q d j k : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {M : Mask m q} {i : Slot q}

def points (qs : List (Query (User m))) : View :=
  (requested qs).filter fun d ↦ 0 < d ∧ d ∈ updateIds qs

theorem mem_points : d ∈ points qs ↔ Checkpoint qs d := by
  rw [points, Finset.mem_filter, mem_requested, mem_updateIds, Checkpoint]

def sawUpdate (qs : List (Query (User m))) (s : View) : Bool :=
  decide (∃ o ∈ s, o ∈ updateIds qs)

theorem sawUpdate_iff : sawUpdate qs s = true ↔ ∃ o ∈ s, IsUpdate qs o := by
  simp only [sawUpdate, decide_eq_true_eq, mem_updateIds]

def joinsBefore (g : DAG) (qs : List (Query (User m))) (d : Nat) (s : View) (x : User m) :
    Bool :=
  decide (∀ j ∈ s, (x,j) ∈ updates qs → j ∉ g.atEvent d → ∀ l ∈ added qs s x, l < j)

theorem joinsBefore_iff : joinsBefore g qs d s x = true ↔ JoinsBefore g qs d s x := by
  simp only [joinsBefore, decide_eq_true_eq, mem_updates, mem_added, JoinsBefore]
  constructor
  · exact fun h u mem up prior a ha b add ↦ h u mem up prior a ⟨ha, b, add⟩
  · rintro h u mem up prior a ⟨ha, b, add⟩
    exact h u mem up prior a ha b add

def restored (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (d : Nat) : Bool :=
  match firstRecovery g qs x s with
  | some e => decide (e ∈ g.atEvent d)
  | none => false

theorem restored_iff : restored g qs x s d = true ↔ Restored g qs x s d := by
  cases found : firstRecovery g qs x s <;> simp [restored, Restored, found]

def pendingLeaf (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) : Bool :=
  decide (∀ d ∈ points qs, joinsBefore g qs d s x = true → restored g qs x s d = true)

theorem pendingLeaf_iff : pendingLeaf g qs x s = true ↔ PendingLeaf g qs x s := by
  simp only [pendingLeaf, decide_eq_true_eq, mem_points, joinsBefore_iff, restored_iff, PendingLeaf]

def pendingRow (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (j : Nat) : Bool :=
  decide (∀ d ∈ points qs, j ∈ g.atEvent d → restored g qs x s d = true)

theorem pendingRow_iff : pendingRow g qs x s j = true ↔ PendingRow g qs x s j := by
  simp only [pendingRow, decide_eq_true_eq, mem_points, restored_iff, PendingRow]

def remaining (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (k : Nat) : Bool :=
  (leaks qs).all fun z ↦ decide (0 < k →
    (M.initial z.1 = true → sawUpdate qs z.2 = true ∧
      (pendingLeaf g qs z.1 z.2 = true → k ≤ later qs z.2 z.1 (lastAdd qs z.2 z.1))) ∧
    (List.finRange (q+1)).all (fun j ↦ decide (M.row j = true → j.val+1 ∈ z.2 →
      (z.1,j.val+1) ∈ updates qs → pendingRow g qs z.1 z.2 (j.val+1) = true →
      k ≤ issuedAfter qs z.2 z.1 (j.val+1))) = true)

theorem remaining_iff : remaining M g qs k = true ↔ Remaining M g qs k := by
  simp only [remaining, List.all_eq_true, Prod.forall, mem_leaks, decide_eq_true_eq,
    sawUpdate_iff, pendingLeaf_iff, List.mem_finRange, true_implies, mem_updates, pendingRow_iff,
    Remaining]

def review (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Bool :=
  remaining (rosterLeast g qs i) g qs k

theorem review_wallet (log : EntryLog g qs) (safe : BeePred g k qs) :
    review g qs k i = true ↔ walletClear g qs k i = true := by
  rw [review, remaining_iff, remaining_clear log safe]

theorem review_iff (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) : review g qs k i = true ↔ Review g qs k i := by
  rw [review_wallet log safe, Timing.review_iff log safe point]

end Proofs.BeeKEM.Security.Live.Wide.Select.Scan
