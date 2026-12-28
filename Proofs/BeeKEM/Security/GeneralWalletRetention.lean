module

public import Proofs.BeeKEM.Security.GeneralWalletLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster.Aligned

open Wide.Select.Scan

variable {U : Type} [DecidableEq U] {P : Suite} {g : DAG} {qs : List (Query U)}
  {i j n k : Nat} {s : View} {x : U} {y : Sample U P}

theorem rotation (log : Aligned y g qs) (sub : s ⊆ y.seen) :
    Archive.Retained y.net s x k (some i) ↔
      i ∈ s ∧ Query.update x i ∈ qs ∧ issuedAfter qs s x i < k := by
  constructor
  · rintro (⟨eq, _⟩ | ⟨idx, kept, eq⟩)
    · contradiction
    obtain rfl := Archive.entry_some eq
    have issued := issued_of_kept kept
    obtain ⟨mem, add | rot⟩ := issued_succ_iff.mp issued
    · cases msg : y.net.msg i <;>
        simp [Archive.entry, Network.isUpdate, msg, Message.Adds] at add eq
    exact ⟨mem, (log.rotate_iff (sub mem)).mpr rot,
      by rw [← log.issued_after sub]; exact (mem_newest issued).mp kept⟩
  · rintro ⟨mem, up, small⟩
    have rot := (log.rotate_iff (sub mem)).mp up
    have issued := issued_succ_iff.mpr ⟨mem, .inr rot⟩
    rw [← log.issued_after sub] at small
    refine .inr ⟨i+1, (mem_newest issued).mpr small, ?_⟩
    cases msg : y.net.msg i <;>
      simp [Archive.entry, Network.isUpdate, msg, Message.Rotates] at rot ⊢

theorem first_initial (log : Aligned y g qs) (sub : s ⊆ y.seen)
    (closed : y.net.dag.Closed s) (has : (y.net.issued s x).Nonempty) :
    ∃ idx ∈ y.net.issued s x, Archive.entry y.net idx = none := by
  let ids := y.net.issued s x
  have least := ids.min'_mem has
  have bound : ∀ j ∈ ids, ids.min' has ≤ j := fun _ hj ↦ ids.min'_le _ hj
  cases idx : ids.min' has with
  | zero => exact ⟨_, idx ▸ least, by rw [Archive.entry]⟩
  | succ i =>
    rw [idx] at least bound
    obtain ⟨mem, add | rot⟩ := issued_succ_iff.mp least
    · refine ⟨_, least, ?_⟩
      cases msg : y.net.msg i <;>
        simp [Archive.entry, Network.isUpdate, msg, Message.Adds] at add ⊢
    have live : (y.net.materialize (y.net.dag.past i)).Member x := by
      obtain ⟨enabled, sent⟩ := y.honest i (sub mem)
      rw [sent] at rot
      cases act : y.ops i <;> simp [act, Action.send, Message.Rotates] at rot
      rw [act] at enabled
      rw [rot]
      exact enabled
    obtain ⟨p, leaf⟩ := live
    obtain ⟨n, old, _⟩ := (log.tied (sub mem)).label leaf
    have le := bound n (issued_subset _ _ (closed _ mem) old)
    cases n with
    | zero => omega
    | succ j =>
      have prior := y.net.dag.ranked (issued_succ_iff.mp old).1
      omega

theorem initial_limit (log : Aligned y g qs) (sub : s ⊆ y.seen)
    (issued : n ∈ y.net.issued s x) (init : Archive.entry y.net n = none) :
    n ≤ lastAdd qs s x + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ j =>
    obtain ⟨mem, add | rot⟩ := issued_succ_iff.mp issued
    · exact Nat.succ_le_succ (Finset.le_sup (f := id)
        (mem_added.mpr ⟨mem, (log.add_iff (sub mem)).mpr add⟩))
    · cases msg : y.net.msg j <;>
        simp [Archive.entry, Network.isUpdate, msg, Message.Rotates] at rot init

theorem initial (log : Aligned y g qs) (sub : s ⊆ y.seen) (closed : y.net.dag.Closed s) :
    Archive.Retained y.net s x k none ↔ later qs s x (lastAdd qs s x) < k := by
  rw [← after_adds, ← log.issued_after sub]
  constructor
  · rintro (⟨_, empty, pos⟩ | ⟨n, kept, entry⟩)
    · simpa [empty] using pos
    have issued := issued_of_kept kept
    have le := log.initial_limit sub issued entry
    refine lt_of_le_of_lt (Finset.card_le_card ?_) ((mem_newest issued).mp kept)
    intro j hj
    obtain ⟨mem, large⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨mem, le.trans_lt large⟩
  · intro small
    by_cases has : (y.net.issued s x).Nonempty
    · right
      by_cases joined : (added qs s x).Nonempty
      · have endAdd : lastAdd qs s x ∈ added qs s x := by
          simpa [lastAdd] using (Finset.sup_mem_of_nonempty (f := id) joined)
        obtain ⟨mem, add⟩ := mem_added.mp endAdd
        have actual := (log.add_iff (sub mem)).mp add
        have issued := issued_succ_iff.mpr ⟨mem, .inl actual⟩
        refine ⟨_, (mem_newest issued).mpr small, ?_⟩
        cases msg : y.net.msg (lastAdd qs s x) <;>
          simp [Archive.entry, Network.isUpdate, msg, Message.Adds] at actual ⊢
      · have zero : lastAdd qs s x = 0 := by
          rw [lastAdd, Finset.not_nonempty_iff_eq_empty.mp joined, Finset.sup_empty]
          rfl
        obtain ⟨n, issued, init⟩ := log.first_initial sub closed has
        refine ⟨n, (mem_newest issued).mpr ?_, init⟩
        rw [zero, log.issued_after sub, ← log.issued_positive sub] at small
        refine lt_of_le_of_lt (Finset.card_le_card ?_) small
        intro j hj
        obtain ⟨mem, large⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨mem, (Nat.zero_le _).trans_lt large⟩
    · exact .inl ⟨rfl, Finset.not_nonempty_iff_eq_empty.mp has, (Nat.zero_le _).trans_lt small⟩

end Proofs.BeeKEM.Security.Live.Roster.Aligned
