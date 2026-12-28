module

public import Proofs.BeeKEM.Security.GeneralRecoveryTail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k r c o j : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View}

namespace Timing

def Suffix (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (r : Nat) : Prop :=
  ∃ c, Asked qs c ∧ ∃ o, o ∈ ctou g qs s ∧ o ∉ g.past c ∧
    ∀ j ∈ splitRows g qs c x o, r < j

theorem Suffix.bound (proof : Suffix g qs x s r) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) (closed : g.Closed s) :
    k ≤ Scan.issuedAfter qs s x r := by
  obtain ⟨d, asked, u, frontier, separate, after⟩ := proof
  have pair : SplitPair g qs d x s u := ⟨asked, leak, frontier, separate⟩
  refine (pair.bound safe).trans (Finset.card_le_card ?_)
  intro e mem
  obtain ⟨old, up, _⟩ := mem_splitRows.mp mem
  have seen := g.event_subset closed (ctou_seen frontier).1 old
  exact Finset.mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨seen, .inr up⟩, after _ mem⟩

theorem Suffix.of_received (point : Checkpoint qs c) (seen : c ∈ s) (closed : g.Closed s)
    (order : ∀ j ∈ s, Query.update x j ∈ qs → j ≤ r → c ∉ g.past j) :
    Suffix g qs x s r := by
  obtain ⟨u, frontier, before⟩ := ctou_covers (g := g) seen point.2.2
  refine ⟨c, point.1, u, frontier, fun old ↦ g.not_past c (before_of_at_before before old), ?_⟩
  intro e mem
  obtain ⟨prior, up, split⟩ := mem_splitRows.mp mem
  rcases Finset.mem_insert.mp before with eq | late
  · subst u
    rw [ite_eq_right (g.not_past c)] at split
    exact (split prior).elim
  · rw [ite_eq_left late] at split
    exact lt_of_not_ge fun le ↦ order e (g.event_subset closed (ctou_seen frontier).1 prior) up le split

theorem Suffix.of_number (point : Checkpoint qs c) (seen : c ∈ s) (closed : g.Closed s)
    (order : r ≤ c) : Suffix g qs x s r :=
  of_received point seen closed fun _ _ _ le before ↦ (g.ranked before).not_ge (le.trans order)

theorem Suffix.of_separate (asked : Asked qs c) (late : ¬ Early g qs c s) (closed : g.Closed s)
    (included : ∀ j ∈ s, Query.update x j ∈ qs → j ≤ r → j ∈ g.atEvent c) :
    Suffix g qs x s r := by
  unfold Early at late
  push Not at late
  obtain ⟨e, seen, up, separate⟩ := late
  obtain ⟨u, frontier, before⟩ := ctou_covers (g := g) seen up
  refine ⟨c, asked, u, frontier, fun old ↦ separate (before_of_at_before before old), ?_⟩
  intro l mem
  obtain ⟨prior, rot, split⟩ := mem_splitRows.mp mem
  apply lt_of_not_ge
  intro le
  have old := included l (g.event_subset closed (ctou_seen frontier).1 prior) rot le
  split at split
  · exact g.not_past c (before_of_before_at split old)
  · exact split old

theorem Suffix.of_updated (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs c) (late : ¬ Early g qs c s) (mem : r ∈ g.atEvent c)
    (up : Query.update x r ∈ qs) : Suffix g qs x s r :=
  of_separate point.1 late (log.closed x s leak) fun j seen rot le ↦
    log.prefix (log.toActual.event point.2.1 point.2.2) mem up
      (log.positive x s leak j seen) rot le

theorem Suffix.of_join (log : Actual g qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs c) (late : ¬ Early g qs c s) (joins : JoinsBefore g qs c s x) :
    Suffix g qs x s (Scan.lastAdd qs s x) := by
  apply of_separate point.1 late (log.closed x s leak)
  intro j seen rot le
  by_contra missing
  exact le.not_gt ((Scan.lastAdd_lt (log.positive x s leak j seen)).mpr (joins j seen rot missing))

def BySuffix (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → (Scan.selectedIssues M qs x s).Nonempty →
    Suffix g qs x s (Scan.lastSelected M qs x s)

theorem BySuffix.uniform (proof : BySuffix M g qs) (log : Actual g qs) :
    M.UniformWallet g qs :=
  fun _ safe ↦ Scan.lastSelected_iff.mpr fun b v leak used ↦
    (proof b v leak used).bound safe leak (log.closed b v leak)

end Timing

open Timing

namespace Scan

def suffix (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (r : Nat) : Bool :=
  decide (∃ d ∈ requested qs, ∃ u ∈ constrained g qs d s, ∀ j ∈ splitRows g qs d x u, r < j)

theorem suffix_iff : suffix g qs x s r = true ↔ Suffix g qs x s r := by
  simp only [suffix, decide_eq_true_eq, mem_requested, mem_constrained, Suffix, and_assoc]

def bySuffix (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  (leaks qs).all fun z ↦
    !(decide (selectedIssues M qs z.1 z.2).Nonempty) ||
      suffix g qs z.1 z.2 (lastSelected M qs z.1 z.2)

theorem bySuffix_iff : bySuffix M g qs = true ↔ BySuffix M g qs := by
  simp only [bySuffix, List.all_eq_true, Prod.forall, mem_leaks, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, suffix_iff, ← imp_iff_not_or, BySuffix]

end Scan

theorem Lottery.clear_of_suffix {t : Transcript (User m)} (log : Actual t.dag t.log)
    (covered : Game.Accept k true t → BySuffix (combined q t.dag t.log) t.dag t.log) :
    Lottery.clear q k t = true :=
  Lottery.clear_iff_combined.mpr fun good ↦ (covered good).uniform log k good.1

end Proofs.BeeKEM.Security.Live.Wide.Select
