module

public import Proofs.BeeKEM.Security.GeneralRecoveryLottery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k r u : Nat} {M : Mask m q} {qs : List (Query (User m))}
  {x : User m} {s : View}

namespace Scan

def selectedIssues (M : Mask m q) (qs : List (Query (User m))) (x : User m) (s : View) : View :=
  let rows := Finset.univ.filter fun j ↦ M.row j = true ∧ j.val+1 ∈ s ∧
    (x,j.val+1) ∈ updates qs
  let ids := rows.image fun j ↦ j.val+1
  if M.initial x then insert (lastAdd qs s x) ids else ids

theorem mem_selectedIssues : r ∈ selectedIssues M qs x s ↔
    (M.initial x = true ∧ r = lastAdd qs s x) ∨
      ∃ j, M.row j = true ∧ j.val+1 ∈ s ∧ Query.update x (j.val+1) ∈ qs ∧ r = j.val+1 := by
  simp only [selectedIssues]
  split <;> rename_i marked <;>
    simp only [marked, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, mem_updates, true_and]
  all_goals
    simp only [and_assoc]
    grind

def lastSelected (M : Mask m q) (qs : List (Query (User m))) (x : User m) (s : View) : Nat :=
  (selectedIssues M qs x s).sup id

theorem lastSelected_mem (used : (selectedIssues M qs x s).Nonempty) :
    lastSelected M qs x s ∈ selectedIssues M qs x s := by
  simpa [lastSelected] using (Finset.sup_mem_of_nonempty (f := id) used)

theorem le_lastSelected (mem : r ∈ selectedIssues M qs x s) : r ≤ lastSelected M qs x s :=
  Finset.le_sup (f := id) mem

theorem lastSelected_le (upper : ∀ e ∈ selectedIssues M qs x s, e ≤ r) :
    lastSelected M qs x s ≤ r :=
  Finset.sup_le upper

theorem issuedAfter_antitone (le : r ≤ u) : issuedAfter qs s x u ≤ issuedAfter qs s x r := by
  apply Finset.card_le_card
  intro j mem
  obtain ⟨old, later⟩ := Finset.mem_filter.mp mem
  exact Finset.mem_filter.mpr ⟨old, le.trans_lt later⟩

theorem lastSelected_iff : M.OutsideWallet qs k ↔
    ∀ b v, Query.compromise b v ∈ qs → (selectedIssues M qs b v).Nonempty →
      k ≤ issuedAfter qs v b (lastSelected M qs b v) := by
  constructor
  · intro ok b v leak used
    obtain ⟨init, rows⟩ := ok b v leak
    rcases mem_selectedIssues.mp (lastSelected_mem used) with ⟨marked, eq⟩ |
        ⟨j, marked, seen, up, eq⟩
    · rw [eq, after_adds]
      exact init marked
    · rw [eq]
      exact rows j marked seen up
  · intro enough b v leak
    have all (i : Nat) (mem : i ∈ selectedIssues M qs b v) : k ≤ issuedAfter qs v b i :=
      (enough b v leak ⟨i, mem⟩).trans (issuedAfter_antitone (le_lastSelected mem))
    refine ⟨fun mark ↦ ?_, fun j mark seen up ↦
      all _ (mem_selectedIssues.mpr (.inr ⟨j, mark, seen, up, rfl⟩))⟩
    rw [← after_adds]
    exact all _ (mem_selectedIssues.mpr (.inl ⟨mark, rfl⟩))

def clearLast (M : Mask m q) (qs : List (Query (User m))) (k : Nat) : Bool :=
  (leaks qs).all fun z ↦
    let marked := selectedIssues M qs z.1 z.2
    decide (marked.Nonempty → k ≤ issuedAfter qs z.2 z.1 (marked.sup id))

theorem clearLast_iff : clearLast M qs k = true ↔ M.OutsideWallet qs k := by
  simp only [clearLast, List.all_eq_true, Prod.forall, mem_leaks, decide_eq_true_eq,
    lastSelected_iff, lastSelected]

theorem clearLast_eq : clearLast M qs k = outsideWallet M qs k := by
  rw [Bool.eq_iff_iff, clearLast_iff, outsideWallet_iff]

end Scan

namespace Lottery

variable {t : Transcript (User m)}

theorem clear_iff_last :
    clear q k t = true ↔ (Game.Accept k true t →
      ∀ x s, Query.compromise x s ∈ t.log →
        (Scan.selectedIssues (combined q t.dag t.log) t.log x s).Nonempty →
        k ≤ Scan.issuedAfter t.log s x
          (Scan.lastSelected (combined q t.dag t.log) t.log x s)) := by
  rw [clear_iff_combined, Scan.lastSelected_iff]

end Lottery

end Proofs.BeeKEM.Security.Live.Wide.Select
