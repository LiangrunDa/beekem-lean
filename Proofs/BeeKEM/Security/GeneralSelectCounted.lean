module

public import Proofs.BeeKEM.Security.GeneralSelectCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k c : Nat} {g : DAG} {qs : List (Query (User m))}
  {i j : Slot q} {b : User m} {s : View}

def Counted (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (NeedsInitial g qs i x →
      k ≤ ((Security.rotations qs s x).filter (Scan.lastAdd qs s x < ·)).card) ∧
    ∀ j, Depends g qs i j → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs →
      k ≤ ((Security.rotations qs s x).filter (j.val+1 < ·)).card

theorem Counted.timed (ok : Counted g qs k i) (c : Nat) :
    (least g qs i).Timed g qs k c := by
  constructor
  · intro x selected s leak
    apply Scan.initAt_iff.mp
    rw [Scan.initAt, Bool.or_eq_true]
    right
    rw [decide_eq_true_eq, Scan.later_eq]
    exact (ok x s leak).1 (least_initial.mp selected)
  · intro j selected x s leak seen up
    exact .inr (.inr (.inr ((ok x s leak).2 j (least_row.mp selected) seen up)))

theorem Actual.gone_count (log : Actual g qs) (safe : BeePred g k qs)
    (asked : Asked qs c) (update : IsUpdate qs c)
    (leak : Query.compromise b s ∈ qs) (gone : Archive.InitialGone qs k c b) :
    k ≤ ((Security.rotations qs s b).filter (Scan.lastAdd qs s b < ·)).card := by
  have result := Scan.initAt_iff.mpr (gone s leak)
  rw [Scan.initAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Scan.afterAdds_iff,
    decide_eq_true_eq, Scan.later_eq] at result
  rcases result with ⟨seen, prior⟩ | many
  · obtain ⟨a, ctr, challenge⟩ := asked
    obtain ⟨o, ho, sub⟩ := ctou_covers (g := g) seen update
    have classified := safe.classify challenge leak ho
    have earlier := (Finset.mem_insert.mp sub).resolve_left classified.2.2.2
    obtain ⟨pos, f, chain, first, last⟩ := classified.1.mp earlier
    have many := chain.many_after (log.closed b s leak) (ctou_seen ho).1 pos last first
    apply many.trans
    apply Finset.card_le_card
    intro l hl
    obtain ⟨logged, late⟩ := Finset.mem_filter.mp hl
    obtain ⟨mem, up⟩ := mem_rotations.mp logged
    exact Finset.mem_filter.mpr ⟨logged, (Scan.lastAdd_lt ((Nat.zero_le _).trans_lt late)).mpr
      fun _ hj u add ↦ prior u _ l hj mem add up late⟩
  · exact many

theorem Actual.counted (log : Actual g qs) (safe : BeePred g k qs)
    (asked : Asked qs c) (update : IsUpdate qs c)
    (timed : (least g qs i).Timed g qs k c) : Counted g qs k i := by
  intro x s leak
  constructor
  · exact fun need ↦ log.gone_count safe asked update leak (timed.1 x (least_initial.mpr need))
  · intro j path seen up
    have closed := log.closed x s leak
    have order := log.order x s leak _ seen up
    obtain ⟨a, ctr, challenge⟩ := asked
    rcases timed.2 j (least_row.mpr path) x s leak seen up with ⟨hc, prior⟩ |
      ⟨early, advance⟩ | last | many
    · exact Archive.count_seen safe challenge update leak closed order hc prior
    · exact Archive.count_advanced safe challenge leak closed order advance early
    · exact (Witness.of_latest ⟨a, ctr, challenge⟩ seen up last).row_count log safe leak
        seen up last.1
    · exact many

theorem counted_iff_timed (log : Actual g qs) (safe : BeePred g k qs)
    (asked : Asked qs c) (update : IsUpdate qs c) :
    Counted g qs k i ↔ (least g qs i).Timed g qs k c :=
  ⟨fun ok ↦ ok.timed c, log.counted safe asked update⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
