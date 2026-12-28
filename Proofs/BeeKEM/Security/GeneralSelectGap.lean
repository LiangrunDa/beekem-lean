module

public import Proofs.BeeKEM.Security.GeneralSelectCounter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m k d n : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View}

def Checkpoint (qs : List (Query (User m))) (d : Nat) : Prop :=
  Asked qs d ∧ 0 < d ∧ IsUpdate qs d

def Gap (k n u : Nat) : Prop := u < n ∨ n + k ≤ u

theorem latest_exists (g : DAG) (pos : 0 < counter qs (g.atEvent d) x) :
    ∃ e, Query.update x e ∈ qs ∧ Archive.LastRotation g qs d x e := by
  rw [counter_eq, Finset.card_pos] at pos
  let events := Security.rotations qs (g.atEvent d) x
  obtain ⟨mem, rot⟩ := mem_rotations.mp (events.max'_mem pos)
  exact ⟨_, rot, mem, fun j hj up ↦ events.le_max' j (mem_rotations.mpr ⟨hj, up⟩)⟩

theorem Witness.of_counter (log : EntryLog g qs) (point : Checkpoint qs d)
    (leak : Query.compromise x s ∈ qs) (seen : ∃ e ∈ s, IsUpdate qs e)
    (le : counter qs (g.atEvent d) x ≤ counter qs s x) : Witness g qs d x s := by
  by_cases pos : 0 < counter qs (g.atEvent d) x
  · obtain ⟨e, up, last⟩ := latest_exists g pos
    have mem := (log.latest_seen (log.toActual.event point.2.1 point.2.2)
      (log.toActual.snapshot leak) last up).mpr le
    exact .of_latest point.1 mem up last
  · exact .of_absent point.1 seen fun j hj up ↦ pos (counter_pos.mpr ⟨j, hj, up⟩)

theorem Witness.difference (h : Witness g qs d x s) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) (closed : g.Closed s) :
    k ≤ (Security.rotations qs s x \ Security.rotations qs (g.atEvent d) x).card := by
  by_cases pos : 0 < k
  · obtain ⟨a, ctr, asked⟩ := h.1
    obtain ⟨o, ho, never⟩ := (h.advanced safe leak).successor pos
    have enough (f : Fin k → Nat) (chain : UpdateChain g qs x f)
        (last : f ⟨k-1, by omega⟩ ∈ g.atEvent o) (outside : f ⟨0,pos⟩ ∉ g.atEvent d) :
        k ≤ (Security.rotations qs s x \ Security.rotations qs (g.atEvent d) x).card := by
      have sub : Finset.univ.image f ⊆
          Security.rotations qs s x \ Security.rotations qs (g.atEvent d) x := by
        intro l hl
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hl
        have active := g.event_subset closed (ctou_seen ho).1 (chain.before_end pos last z)
        refine Finset.mem_sdiff.mpr ⟨mem_rotations.mpr ⟨active, chain.present z⟩, ?_⟩
        intro old
        apply outside
        have present := (mem_rotations.mp old).1
        rcases (show (⟨0,pos⟩ : Fin k) ≤ z from Nat.zero_le _).eq_or_lt with eq | lt
        · rwa [eq]
        · exact g.event_closed d _ present (chain.ordered lt)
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

theorem Checkpoint.gap (point : Checkpoint qs d) (log : EntryLog g qs)
    (safe : BeePred g k qs) (leak : Query.compromise x s ∈ qs)
    (seen : ∃ e ∈ s, IsUpdate qs e) :
    Gap k (counter qs (g.atEvent d) x) (counter qs s x) := by
  rcases lt_or_ge (counter qs s x) (counter qs (g.atEvent d) x) with early | le
  · exact .inl early
  have view := log.toActual.snapshot leak
  have witness := Witness.of_counter log point leak seen le
  have many := witness.difference safe leak view.closed
  have sub := (log.prefix_iff (log.toActual.event point.2.1 point.2.2) view).mpr le
  right
  rw [counter_eq, counter_eq, Nat.add_comm]
  exact (Nat.add_le_add_right many _).trans_eq (Finset.card_sdiff_add_card_eq_card sub)

def Interval (g : DAG) (qs : List (Query (User m))) (k n : Nat) (x : User m) (s : View) : Prop :=
  Gap k n (counter qs s x) ∨
    ((∃ e ∈ s, IsUpdate qs e) ∧ ∃ d, Checkpoint qs d ∧
      n ≤ counter qs (g.atEvent d) x ∧ counter qs (g.atEvent d) x ≤ counter qs s x)

theorem Interval.gap (ok : Interval g qs k n x s) (log : EntryLog g qs)
    (safe : BeePred g k qs) (leak : Query.compromise x s ∈ qs) :
    Gap k n (counter qs s x) := by
  rcases ok with done | ⟨seen, d, point, lower, upper⟩
  · exact done
  · have enough := (point.gap log safe leak seen).resolve_left upper.not_gt
    exact .inr ((Nat.add_le_add_right lower k).trans enough)

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
