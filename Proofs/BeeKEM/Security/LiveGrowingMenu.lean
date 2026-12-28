module

public import Proofs.BeeKEM.Security.LiveGrowingChoiceFamily
public import Proofs.BeeKEM.Security.NeighborhoodPublic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open Wide Wide.Select Wide.Select.Neighborhood

variable {m q k r : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {tr : Transcript (User m)}

def fixed (a : User m) (q : Nat) : Menu m q 1 where
  mask j _ := Four.mark a j
  active _ _ := Four.active a _
  fallback := 0

def choices (a b : User m) (q : Nat) : Menu m q 2 where
  mask i j := Four.mark (lead a b j) i
  active _ _ := Four.active _ _
  fallback := 0

def center (m q : Nat) : Menu m q 1 where
  mask j _ := ⟨fun _ ↦ true, (Four.mark (0 : User m) j).row⟩
  active _ _ := Four.active (0 : User m) _
  fallback := 0

def omitFirst (a : User m) (i : Wide.Slot q) : Mask m q where
  initial u := decide (u ≠ a)
  row j := decide (j.val ≠ 0 ∧ j ≤ i)

theorem center_distance (a : User m) (i : Wide.Slot q) :
    distance ((center m q).mask i 0) (Four.mark a i) = 1 := by
  have eq : delta ((center m q).mask i 0) (Four.mark a i) = {.inl a} := by
    ext x
    cases x <;> simp [mem_delta, center, value, Four.mark]
  rw [distance, eq, Finset.card_singleton]

theorem through_distance (a : User m) (i : Wide.Slot q) :
    distance ((through m q).mask i 0) (omitFirst a i) = 2 := by
  have eq : delta ((through m q).mask i 0) (omitFirst a i) = {.inl a, .inr 0} := by
    ext x
    cases x with
    | inl u => simp [mem_delta, through, value, omitFirst]
    | inr j =>
      by_cases zero : j = 0
      · subst j
        simp [mem_delta, through, value, omitFirst]
      · simp [mem_delta, through, value, omitFirst, zero]
  simp [distance, eq]

namespace History

variable (trace : History a b xs k r tr) (good : (a :: b :: xs).Nodup)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5)

include trace good which

theorem ready_four : ReadyAt k i tr (Four.mark a i) := by
  have cert := trace.certified good which
  exact ⟨cert.2.2.required, cert.2.1.timed⟩

theorem fixed_covered : (fixed a q).CoversRequired k i tr :=
  ⟨0, trace.ready_four good which⟩

theorem center_covered : (expand (center m q) 1).CoversRequired k i tr :=
  (covers_iff _ _ _ _ _).mpr ⟨Four.mark a i, Four.active _ _,
    ⟨0, (center_distance a i).le⟩, trace.ready_four good which⟩

theorem through_required : (omitFirst a i).Required tr.dag tr.log := by
  intro j mark
  have upper : j ≤ i := (of_decide_eq_true (show decide (j.val ≠ 0 ∧ j ≤ i) = true from mark)).2
  have other (u : User m) (up : Query.update u (j.val+1) ∈ tr.log) (ne : u ≠ a) :
      3 ∈ tr.dag.past (j.val+1) := by
    have late : xs.length+4 ≤ j.val+1 :=
      le_of_not_gt fun lt ↦ ne (trace.early_sender good up lt)
    have order : j.val ≤ i.val := upper
    exact (trace.prior (j.val+1) (by omega)).1
  constructor
  · rintro x ⟨u, up, ne, _, stale⟩
    apply decide_eq_true
    intro own
    subst x
    exact stale ⟨3, other u up ne.symm, by decide, trace.updates.2,
      fun l _ author add ↦ (trace.never_add good add).elim⟩
  · intro l dep
    refine decide_eq_true (show l.val ≠ 0 ∧ l ≤ i from ⟨?_, dep.lt.le.trans upper⟩)
    intro zero
    obtain ⟨u, x, up, ne, _, sent, last⟩ := dep
    obtain rfl : x = a := trace.early_sender good sent (by omega)
    have := last.2 3 (Finset.mem_insert_of_mem (other u up ne.symm)) trace.updates.2
    omega

theorem through_safe : (omitFirst a i).Safe tr.dag tr.log k (i.val+1) := by
  apply Mask.Safe.of_seen (M := omitFirst a i) (trace.certified good which).2.1.1
  intro x s leak j selected seen _
  obtain ⟨ne, le⟩ : j.val ≠ 0 ∧ j ≤ i := of_decide_eq_true selected
  refine ⟨Nat.succ_le_succ le, ?_⟩
  obtain ⟨u, c, hit⟩ : ∃ u c, Query.challenge u c (i.val+1) ∈ tr.log := by
    rcases which with eq | eq
    · rw [eq]
      exact ⟨a, _, trace.first.1⟩
    · rw [eq]
      exact ⟨b, _, trace.second.1⟩
  obtain ⟨sa, sb, eq, received⟩ := trace.exchanged
  rw [eq] at hit leak
  apply received _ _ _ ((logs.mp hit).resolve_left (by simp)) (Nat.succ_pos _) _ _
  apply (logs.mp leak).resolve_left
  intro early
  rw [(Query.compromise.inj early).2, Finset.mem_singleton] at seen
  omega

theorem through_covered : (expand (through m q) 2).CoversRequired k i tr :=
  (covers_iff _ _ _ _ _).mpr ⟨omitFirst a i, decide_eq_true
    (show i.val ≠ 0 ∧ i ≤ i from ⟨by omega, le_rfl⟩), ⟨0, (through_distance a i).le⟩,
    trace.through_required good which, (trace.through_safe good which).timed⟩

section Distance

variable {M : Mask m q} (time : M.Timed tr.dag tr.log k (i.val+1))

include time
omit good

theorem missing_creator (two : 2 ≤ k) : M.initial a = false := by
  apply Bool.eq_false_iff.mpr
  intro marked
  obtain ⟨d, _, seen | enough⟩ := time.1 a marked _ trace.early.1
  · have := Finset.mem_singleton.mp seen.2
    omega
  · have sub : ((rotations tr.log {1} a).filter (d < ·)) ⊆ ({1} : View) :=
      fun _ mem ↦ (mem_rotations.mp (Finset.mem_filter.mp mem).1).1
    have count := Finset.card_le_card sub
    rw [Finset.card_singleton] at count
    omega

theorem missing_update (positive : 0 < k) : M.row 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro marked
  have old : 1 ∈ tr.dag.past (i.val+1) := by
    rcases which with eq | eq
    · rw [eq]
      exact trace.restored.1.before
    · rw [eq]
      exact trace.restored.2.before
  have at3 := (trace.prior _ which).1
  have checks := time.2 0 marked a {1} trace.early.1 (Finset.mem_singleton_self 1) trace.updates.1
  rcases checks with seen | future | last | many
  · have := Finset.mem_singleton.mp seen.1
    omega
  · obtain ⟨u, mem, _, late⟩ := future.2 positive
    obtain rfl := Finset.mem_singleton.mp mem
    exact late old
  · exact (by decide : ¬ 3 ≤ 1)
      (last.2 3 (Finset.mem_insert_of_mem at3) trace.updates.2)
  · have eq : ((rotations tr.log {1} a).filter (1 < ·)) = ∅ := by
      ext u
      simp only [Finset.mem_filter, mem_rotations, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      rintro ⟨⟨rfl, _⟩, lt⟩
      exact (lt_irrefl _ lt)
    change k ≤ ((rotations tr.log {1} a).filter (1 < ·)).card at many
    rw [eq, Finset.card_empty] at many
    omega

theorem through_lower (two : 2 ≤ k) (j : Fin 1) :
    2 ≤ distance ((through m q).mask i j) M := by
  have sub : ({.inl a, .inr 0} : Finset (Coord m q)) ⊆ delta ((through m q).mask i j) M := by
    intro y mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · simp [mem_delta, value, through, trace.missing_creator which time two]
    · simp [mem_delta, value, through, trace.missing_update which time (by omega)]
  simpa [distance] using Finset.card_le_card sub

end Distance

theorem through_iff (two : 2 ≤ k) (R : Nat) :
    (expand (through m q) R).CoversRequired k i tr ↔ 2 ≤ R := by
  rw [covers_iff]
  constructor
  · rintro ⟨_, _, ⟨j, bound⟩, _, time⟩
    exact (trace.through_lower which time two j).trans bound
  · intro le
    exact near_mono _ _ _ le (fun _ h ↦ h)
      ((covers_iff _ _ _ _ _).mp (trace.through_covered good which))

end History

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
