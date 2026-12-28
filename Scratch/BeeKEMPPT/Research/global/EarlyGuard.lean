import Proofs.BeeKEM.Security.LivePrefixSafe
import Proofs.BeeKEM.Security.LiveState

namespace Proofs.BeeKEM.Security.Live.EarlyGuard

open Agreement

variable {U : Type} {g d : DAG} {ys qs : List (Query U)}
  {k c n : Nat} {u x : U} {s : View}

def pair (g : DAG) (k c : Nat) (qs : List (Query U)) (x : U) (s : View) : Prop :=
  ∀ o ∈ ctou g qs s, FSU g k qs c x o ∨ PCS g qs c x o ∨ CFS g k qs c x o

def ready (g : DAG) (k c : Nat) (qs : List (Query U)) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → pair g k c qs x s

theorem pair_same_updates
    (eq : ∀ y i, Query.update y i ∈ ys ↔ Query.update y i ∈ qs) :
    pair g k c ys x s ↔ pair g k c qs x s := by
  have chains (f : Fin k → Nat) : UpdateChain g ys x f ↔ UpdateChain g qs x f :=
    ⟨fun a ↦ ⟨fun i ↦ (eq _ _).mp (a.present i), a.ordered⟩,
      fun a ↦ ⟨fun i ↦ (eq _ _).mpr (a.present i), a.ordered⟩⟩
  simp only [pair, ctou, Set.mem_ofPred_eq, LatestAt, IsUpdate, FSU, PCS, CFS, eq, chains]

private theorem with_target (h : StableLog g d ys qs) (old : c ∈ generated ys)
    (u : U) (n : Nat) :
    StableLog g d (.challenge u n c :: ys) (.challenge u n c :: qs) := by
  have same : generated (.challenge u n c :: ys) = generated ys := by
    simp only [generated, Roster.events, List.filterMap_cons, Roster.item]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨zs, e⟩ := h.prefix
    exact ⟨zs, congrArg (List.cons (Query.challenge u n c)) e⟩
  · rw [same]
    exact h.positive
  · rw [same]
    exact h.same
  · rw [same]
    exact h.closed
  · rw [same]
    simpa only [Roster.events, List.filterMap_cons, Roster.item] using h.events
  · intro y t leak
    rw [same]
    exact h.leak y t (by simpa using leak)
  · intro y m i ask pos
    rw [same]
    rcases List.mem_cons.mp ask with eq | mem
    · cases eq
      exact old
    exact h.challenge y m i mem pos

theorem pair_stable (h : StableLog g d ys qs) (old : c ∈ generated ys)
    (leak : Query.compromise x s ∈ ys) :
    pair g k c ys x s ↔ pair d k c qs x s := by
  have h' := with_target h old x 0
  have a : Query.challenge x 0 c ∈ Query.challenge x 0 c :: ys := List.mem_cons_self
  have b : Query.compromise x s ∈ Query.challenge x 0 c :: ys := List.mem_cons_of_mem _ leak
  rw [pair_same_updates (qs := .challenge x 0 c :: ys) (by simp),
      pair_same_updates (ys := qs) (qs := .challenge x 0 c :: qs) (by simp)]
  unfold pair
  refine forall_congr' fun o ↦ ?_
  rw [← h'.latest_set b]
  refine forall_congr' fun z ↦ ?_
  have early := h'.leak _ _ b (ctou_seen z).1
  rw [h'.fsu early, h'.pcs a, h'.cfs a early]

theorem ready_stable (h : StableLog g d ys qs) (old : c ∈ generated ys) :
    ready d k c qs ↔ ready g k c ys ∧
      ∀ y t, Query.compromise y t ∈ qs → Query.compromise y t ∉ ys → pair d k c qs y t := by
  constructor
  · intro ok
    refine ⟨fun y t leak ↦ ?_, fun y t leak _ ↦ ok y t leak⟩
    exact (pair_stable h old leak).mpr (ok y t (h.prefix.subset leak))
  · rintro ⟨front, back⟩ y t leak
    by_cases seen : Query.compromise y t ∈ ys
    · exact (pair_stable h old seen).mp (front y t seen)
    exact back y t leak seen

theorem ready_before_request :
    ready g k c (ys ++ [.compromise x s]) ↔ ready g k c ys ∧ pair g k c ys x s := by
  have same (y : U) (t : View) :
      pair g k c (ys ++ [.compromise x s]) y t ↔ pair g k c ys y t :=
    pair_same_updates (by simp)
  constructor
  · intro ok
    refine ⟨fun y t leak ↦ ?_, (same x s).mp (ok x s (by simp))⟩
    exact (same y t).mp (ok y t (List.mem_append_left _ leak))
  · rintro ⟨front, now⟩ y t leak
    apply (same y t).mpr
    rcases List.mem_append.mp leak with earlier | last
    · exact front y t earlier
    cases List.mem_singleton.mp last
    exact now

theorem before_challenge (h : StableLog g d ys qs) (old : c ∈ generated ys)
    (asked : Query.challenge u n c ∈ qs) (ok : BeePred d k qs) :
    ready g k c ys :=
  ((ready_stable h old).mp (ok u n c asked)).1

theorem physical_iff (updates : ∀ y i, Query.update y i ∈ ys ↔ Query.update y i ∈ qs)
    (leaks : ∀ y t, Query.compromise y t ∈ ys ↔ Query.compromise y t ∈ qs)
    (used : Query.challenge u n c ∈ ys)
    (only : ∀ y m i, Query.challenge y m i ∈ ys → i = c) :
    BeePred g k ys ↔ ready g k c qs := by
  constructor
  · intro ok y t leak
    apply (pair_same_updates updates).mp
    exact ok u n c used y t ((leaks y t).mpr leak)
  · intro ok y m i asked z t leak
    rw [only y m i asked]
    exact (pair_same_updates updates).mpr (ok z t ((leaks z t).mp leak))

theorem start_snapshot {P : Suite} {Ω : Type} [DecidableEq U] (D : Data U Ω P n)
    (w : Ω) (x : U) (pos : 0 < k) :
    D.snapshot ⟨w, none⟩ k x =
      ⟨∅, 0, none, [], [(D.initial w x, (D.keys w).sk (D.initial w x))]⟩ := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | succ i =>
    simp [Data.snapshot, State.inbox, State.count, Data.personalKeys, Data.pending]

theorem empty_snapshot_iff :
    BeePred g k (Query.compromise x ∅ :: qs) ↔ BeePred g k qs := by
  have same (j : Nat) (z : U) (t : View) :
      pair g k j (Query.compromise x ∅ :: qs) z t ↔ pair g k j qs z t :=
    pair_same_updates (by simp)
  constructor
  · intro ok y m i a z t b
    exact (same i z t).mp (ok y m i (List.mem_cons_of_mem _ a) z t (List.mem_cons_of_mem _ b))
  · intro ok y m i a z t b
    apply (same i z t).mpr
    rcases List.mem_cons.mp b with h | h
    · cases h
      intro o ho
      exact (Finset.notMem_empty o (ctou_seen ho).1).elim
    exact ok y m i (by simpa using a) z t h

theorem all_initial_iff (xs : List U) :
    BeePred g k (xs.map (fun x ↦ Query.compromise x ∅) ++ qs) ↔ BeePred g k qs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact empty_snapshot_iff.trans ih

#print axioms pair_stable
#print axioms ready_stable
#print axioms ready_before_request
#print axioms before_challenge
#print axioms physical_iff
#print axioms start_snapshot
#print axioms all_initial_iff

end Proofs.BeeKEM.Security.Live.EarlyGuard
