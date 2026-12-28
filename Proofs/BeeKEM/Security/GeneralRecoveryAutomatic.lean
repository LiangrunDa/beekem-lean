module

public import Proofs.BeeKEM.Security.GeneralRecoveryChoose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k r : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i : Slot q}

namespace Timing

def Automatic (g : DAG) (qs : List (Query (User m))) (i : Slot q)
    (x : User m) (s : View) (r : Nat) : Prop :=
  (RosterNeeds g qs i x → r = Scan.lastAdd qs s x →
    (∃ o ∈ s, IsUpdate qs o) ∧ (Rejoined g qs x s → ¬ PendingLeaf g qs x s)) ∧
  ∀ e, firstRecovery g qs x s = some e → e ∈ g.atEvent (i.val+1) →
    ∀ j, RosterDepends g qs i j → ¬ Asked qs (j.val+1) → e ∉ g.atEvent (j.val+1) →
      ∀ l, RosterRow g qs j l → l.val+1 ∈ s → Query.update x (l.val+1) ∈ qs →
        r = l.val+1 → PastAll g qs s r → ¬ PendingRow g qs x s r

theorem Automatic.suffix (ok : Automatic g qs i x s r) (log : EntryLog g qs)
    (safe : BeePred g k qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs (i.val+1))
    (used : r ∈ Scan.selectedIssues (rosterLeast g qs i) qs x s) :
    Suffix g qs x s r := by
  by_contra miss
  rcases Scan.mem_selectedIssues.mp used with ⟨marked, rfl⟩ | ⟨l, marked, seen, up, rfl⟩
  · obtain ⟨seen, check⟩ := ok.1 (rosterLeast_initial.mp marked) rfl
    exact check (rejoined_of_missing log.toActual leak miss)
      (pending_leaf_of_missing log safe leak seen miss)
  · have pending := pending_row_of_missing log safe leak seen up miss
    obtain ⟨e, first, mem, j, path, edge, unasked, missed⟩ :=
      pending.parent log.toActual point (rosterLeast_row.mp marked) seen up
    exact ok.2 e first mem j path unasked missed l edge seen up rfl
      (past_of_missing log leak seen up miss) pending

theorem Automatic.of_selective (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs (i.val+1))
    (first : RosterNeeds g qs i x → LocalOrder g qs i x s)
    (next : Restored g qs x s (i.val+1) → PassedOn g qs i x s) :
    Automatic g qs i x s r := by
  refine ⟨fun need _ ↦ ⟨(first need).1, fun _ ↦
    (first need).settled log.toActual point next⟩, ?_⟩
  intro e found mem j path unasked _ l edge seen up _ _ _
  have new := next ⟨e, found, mem⟩ j path unasked (.inr ⟨l, edge, seen, up⟩)
  exact log.recovered leak new edge.required up seen

theorem Automatic.of_delivery (log : Actual g qs) (point : Checkpoint qs (i.val+1))
    (first : RosterNeeds g qs i x → EarlyEntries g qs i x s)
    (forward : ∀ e, firstRecovery g qs x s = some e → e ∈ g.atEvent (i.val+1) →
      Relayed g qs i x e) : Automatic g qs i x s r := by
  refine ⟨fun need _ ↦ ⟨(first need).1, fun _ ↦
    (first need).settled log point forward⟩, ?_⟩
  intro e found mem j path unasked missed _ edge _ up _ _ _
  exact missed (forward e found mem j path unasked (inUse_of_row log edge up))

theorem Automatic.of_observed
    (first : RosterNeeds g qs i x → ∃ d, Checkpoint qs d ∧ d ∈ s ∧
      ∀ j ∈ s, Query.update x j ∈ qs → d ∈ g.past j → Scan.lastAdd qs s x < j)
    (rows : ∀ j, RosterDepends g qs i j → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs →
      ∃ d, Checkpoint qs d ∧ d ∈ s ∧ d ∉ g.past (j.val+1)) :
    Automatic g qs i x s r := by
  constructor
  · intro need _
    obtain ⟨d, point, seen, before⟩ := first need
    refine ⟨⟨d, seen, point.2.2⟩, fun rejoined _ ↦ ?_⟩
    obtain ⟨j, mem, up, later, le⟩ := rejoined d point seen
    exact le.not_gt (before j mem up later)
  · rintro _ _ _ _ path _ _ l edge seen up rfl past _
    obtain ⟨d, point, mem, after⟩ := rows l (path.tail edge) seen up
    exact after (past d point mem)

theorem Automatic.of_later (log : Actual g qs) (leak : Query.compromise x s ∈ qs)
    (later : Through qs s (i.val+1))
    (enrolled : RosterNeeds g qs i x → JoinedFirst qs x ∨ Through qs s (Scan.lastAdd qs s x)) :
    Automatic g qs i x s r := by
  apply of_observed
  · intro need
    rcases enrolled need with first | seen
    · exact later.initial log leak (.inl first)
    · exact seen.initial log leak (.inr le_rfl)
  · intro j path _ _
    exact later.row ((Finset.mem_insert.mp path.in_view).elim Eq.le
      (fun h ↦ (g.ranked h).le)) g

theorem Choose.bySuffix (proof : Choose (q := q) g qs (Automatic g qs))
    (log : EntryLog g qs) (safe : BeePred g k qs) : BySuffix (combined q g qs) g qs := by
  intro b v leak used
  rcases proof b v leak used with found | ⟨_, point, mem, ok⟩
  · exact found
  · exact ok.suffix log safe leak point mem

theorem choose_iff_suffix (log : EntryLog g qs) (safe : BeePred g k qs) :
    Choose (q := q) g qs (Automatic g qs) ↔ BySuffix (combined q g qs) g qs :=
  ⟨fun ok ↦ ok.bySuffix log safe, fun ok b v leak used ↦ .inl (ok b v leak used)⟩

theorem Choose.uniform (proof : Choose (q := q) g qs (Automatic g qs))
    (log : EntryLog g qs) : (combined q g qs).UniformWallet g qs :=
  fun l safe ↦ (proof.bySuffix log safe).uniform log.toActual l safe

theorem Choose.of_selective (log : EntryLog g qs)
    (ok : ∀ i : Slot q, Checkpoint qs (i.val+1) → Selective g qs i) :
    Choose (q := q) g qs (Automatic g qs) := by
  apply Choose.of_all
  intro a b v _ point leak _
  obtain ⟨first, next⟩ := ok a point b v leak
  exact Automatic.of_selective log leak point first next

theorem Choose.of_delivery (log : Actual g qs)
    (ok : ∀ i : Slot q, Checkpoint qs (i.val+1) → Delivery g qs i) :
    Choose (q := q) g qs (Automatic g qs) := by
  apply Choose.of_all
  intro a b v _ point leak _
  obtain ⟨first, next⟩ := ok a point b v leak
  exact Automatic.of_delivery log point first next

theorem Choose.of_later (log : Actual g qs)
    (ok : ∀ i : Slot q, Checkpoint qs (i.val+1) → ReceivedLater g qs i) :
    Choose (q := q) g qs (Automatic g qs) := by
  apply Choose.of_all
  intro a b v r point leak used
  obtain ⟨later, enrolled⟩ := ok a point b v leak ⟨r, used⟩
  exact Automatic.of_later log leak later enrolled

end Timing

open Timing

namespace Lottery

variable {t : Transcript (User m)}

theorem clear_of_automatic (log : EntryLog t.dag t.log)
    (h : Game.Accept k true t → Choose (q := q) t.dag t.log (Automatic t.dag t.log)) :
    clear q k t = true :=
  clear_iff_combined.mpr fun good ↦ (h good).uniform log k good.1

theorem clear_of_automatic_test (log : Actual t.dag t.log)
    (h : Game.Accept k true t → Scan.bySuffix (combined q t.dag t.log) t.dag t.log = true) :
    clear q k t = true :=
  clear_of_suffix log fun good ↦ Scan.bySuffix_iff.mp (h good)

end Lottery

end Proofs.BeeKEM.Security.Live.Wide.Select
