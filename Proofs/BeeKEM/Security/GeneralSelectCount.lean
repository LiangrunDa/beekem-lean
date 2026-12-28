module

public import Proofs.BeeKEM.Security.GeneralSelectWitness

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {U : Type} {k d e : Nat} {x : U} {g : DAG} {qs : List (Query U)} {s : View}

theorem Witness.row_count (h : Witness g qs d x s) (log : Actual g qs)
    (safe : BeePred g k qs) (leak : Query.compromise x s ∈ qs)
    (mem : e ∈ s) (rot : Query.update x e ∈ qs) (prior : e ∈ g.atEvent d) :
    k ≤ ((Security.rotations qs s x).filter (e < ·)).card := by
  obtain ⟨a, ctr, asked⟩ := h.1
  exact Archive.count_advanced safe asked leak (log.closed x s leak)
    (log.order x s leak e mem rot) (h.advanced safe leak) prior

theorem Witness.leaf_count [DecidableEq U] (h : Witness g qs d x s) (log : Actual g qs)
    (safe : BeePred g k qs) (leak : Query.compromise x s ∈ qs)
    (joins : JoinsBefore g qs d s x) :
    k ≤ ((Security.rotations qs s x).filter (Scan.lastAdd qs s x < ·)).card := by
  by_cases pos : 0 < k
  · obtain ⟨a, ctr, asked⟩ := h.1
    obtain ⟨o, ho, never⟩ := (h.advanced safe leak).successor pos
    have enough (f : Fin k → Nat) (chain : UpdateChain g qs x f)
        (last : f ⟨k-1, by omega⟩ ∈ g.atEvent o) (outside : f ⟨0,pos⟩ ∉ g.atEvent d) :
        k ≤ ((Security.rotations qs s x).filter (Scan.lastAdd qs s x < ·)).card := by
      have active (z : Fin k) : f z ∈ s :=
        g.event_subset (log.closed x s leak) (ctou_seen ho).1 (chain.before_end pos last z)
      have first := active ⟨0,pos⟩
      have after := (Scan.lastAdd_lt (log.positive x s leak _ first)).mpr
        (joins _ first (chain.present _) outside)
      have sub : Finset.univ.image f ⊆
          (Security.rotations qs s x).filter (Scan.lastAdd qs s x < ·) := by
        intro l hl
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_filter.mpr ⟨mem_rotations.mpr ⟨active z, chain.present z⟩,
          after.trans_le (chain.strictMono.monotone (show (⟨0,pos⟩ : Fin k) ≤ z from Nat.zero_le _))⟩
      simpa [Finset.card_image_of_injective _ chain.strictMono.injective] using
        Finset.card_le_card sub
    rcases safe a ctr d asked x s leak o ho with fsu | pcs | cfs
    · obtain ⟨_, f, steps, first, last⟩ := fsu
      exact enough f steps last (fun old ↦ g.not_past d (before_of_before_at first old))
    · exact (never pcs.before).elim
    · obtain ⟨_, f, steps, last, first, _⟩ := cfs
      exact enough f steps last (fun old ↦
        (Finset.mem_insert.mp old).elim (Ne.symm first.1) first.2.2)
  · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)

variable {m q : Nat} {qs' : List (Query (User m))} {b : User m} {i j : Slot q}

theorem Actual.absent (log : Actual g qs') (need : RequiresInitial g qs' i b)
    (prior : InOrder qs' (g.past (i.val+1)) b) :
    ∀ l ∈ g.atEvent (i.val+1), Query.update b l ∉ qs' := by
  obtain ⟨a, up, ne, _, old⟩ := need
  intro l hl rot
  rcases Finset.mem_insert.mp hl with eq | mem
  · subst l
    exact ne (log.unique _ (Nat.succ_pos _) _ _ rot up)
  · exact old ⟨l, mem, log.past _ (Nat.succ_pos _) ⟨a, up⟩ l mem, rot, prior l mem rot⟩

theorem Actual.latest (log : Actual g qs') (edge : RequiresRow g qs' i j)
    (rot : Query.update b (j.val+1) ∈ qs') :
    Archive.LastRotation g qs' (i.val+1) b (j.val+1) := by
  obtain ⟨a, up, last⟩ := edge.latest
  obtain rfl := log.unique _ (Nat.succ_pos _) _ _ rot up
  exact last

theorem Witness.of_initial (log : Actual g qs') (asked : Asked qs' (i.val+1))
    (need : RequiresInitial g qs' i b) (prior : InOrder qs' (g.past (i.val+1)) b)
    (seen : ∃ e ∈ s, IsUpdate qs' e) : Witness g qs' (i.val+1) b s :=
  .of_absent asked seen (log.absent need prior)

theorem Witness.of_row (log : Actual g qs') (asked : Asked qs' (i.val+1))
    (edge : RequiresRow g qs' i j) (seen : j.val+1 ∈ s) (rot : Query.update b (j.val+1) ∈ qs') :
    Witness g qs' (i.val+1) b s :=
  .of_latest asked seen rot (log.latest edge rot)

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
