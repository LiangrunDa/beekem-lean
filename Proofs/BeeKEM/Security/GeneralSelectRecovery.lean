module

public import Proofs.BeeKEM.Security.GeneralSelectEntries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {U : Type} {k c : Nat} {x : U} {g : DAG} {qs : List (Query U)} {s : View}

def Early (g : DAG) (qs : List (Query U)) (c : Nat) (s : View) : Prop :=
  ∀ i ∈ s, IsUpdate qs i → i ∈ g.past c

def NewRotation (qs : List (Query U)) (v : View) (x : U) (s : View) : Prop :=
  ∃ e ∈ v, Query.update x e ∈ qs ∧ e ∉ s

theorem witness_of_not_early (asked : Asked qs c) (late : ¬ Early g qs c s) :
    Witness g qs c x s := by
  unfold Early at late
  push Not at late
  obtain ⟨i, mem, up, after⟩ := late
  exact ⟨asked, i, mem, up, fun _ prior _ before ↦ after (before_of_before_at before prior)⟩

theorem Early.recovery_after (early : Early g qs c s) (safe : BeePred g k qs)
    (asked : Asked qs c) (leak : Query.compromise x s ∈ qs)
    (seen : ∃ o ∈ s, IsUpdate qs o) :
    ∃ e ∈ g.atEvent c, Query.update x e ∈ qs ∧ ∀ o ∈ s, IsUpdate qs o → o < e := by
  classical
  let us := s.filter (IsUpdate qs)
  obtain ⟨i, hi, up⟩ := seen
  have nonempty : us.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, up⟩⟩
  obtain ⟨mem, rot⟩ := Finset.mem_filter.mp (us.max'_mem nonempty)
  obtain ⟨o, ho, before⟩ := ctou_covers (g := g) mem rot
  obtain ⟨a, ctr, query⟩ := asked
  have prior := early o (ctou_seen ho).1 (ctou_seen ho).2
  obtain ⟨e, next, later, covered⟩ := (safe.classify query leak ho).2.1.mp prior
  refine ⟨e, covered, next, ?_⟩
  intro j hj old
  exact (us.le_max' j (Finset.mem_filter.mpr ⟨hj, old⟩)).trans_lt
    (g.ranked (before_of_at_before before later))

theorem Early.recovery (early : Early g qs c s) (safe : BeePred g k qs)
    (asked : Asked qs c) (leak : Query.compromise x s ∈ qs)
    (seen : ∃ o ∈ s, IsUpdate qs o) : NewRotation qs (g.atEvent c) x s := by
  obtain ⟨e, mem, up, later⟩ := early.recovery_after safe asked leak seen
  exact ⟨e, mem, up, fun he ↦ (Nat.lt_irrefl e) (later e he ⟨x, up⟩)⟩

variable {m q : Nat} {qs' : List (Query (User m))} {b : User m} {i j : Slot q}

theorem EntryLog.input_entered (log : EntryLog g qs') (edge : RequiresRow g qs' i j)
    (up : Query.update b (j.val+1) ∈ qs') : Entered qs' (g.past (i.val+1)) b :=
  (log.entered _ (Nat.succ_pos _) _ up).mono (g.past_closed _ _ edge.before)

theorem EntryLog.recovered (log : EntryLog g qs') (leak : Query.compromise b s ∈ qs')
    (next : NewRotation qs' (g.past (i.val+1)) b s) (edge : RequiresRow g qs' i j)
    (up : Query.update b (j.val+1) ∈ qs') : j.val+1 ∉ s := by
  obtain ⟨e, mem, fresh, unseen⟩ := next
  obtain ⟨a, sent, _⟩ := Direct.row_owner log.toActual edge up
  have pos := log.past _ (Nat.succ_pos _) ⟨a, sent⟩ e mem
  have last := log.toActual.latest edge up
  exact fun seen ↦ (log.later leak pos fresh unseen _ seen up).not_ge
    (last.2 _ (Finset.mem_insert_of_mem mem) fresh)

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
