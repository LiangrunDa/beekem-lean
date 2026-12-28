module

public import Proofs.BeeKEM.Security.GeneralWalletCapacity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Scan

open Timing

variable {m q k r c o : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {M : Mask m q} {i : Slot q}

def requested (qs : List (Query (User m))) : View :=
  (qs.filterMap fun
    | .challenge _ _ d => some d
    | _ => none).toFinset

theorem mem_requested : c ∈ requested qs ↔ Asked qs c := by
  rw [requested, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨r, mem, eq⟩
    cases r <;> simp at eq
    subst c
    exact ⟨_, _, mem⟩
  · rintro ⟨a, n, h⟩
    exact ⟨_, h, rfl⟩

def updateIds (qs : List (Query (User m))) : View := ((updates qs).map Prod.snd).toFinset

theorem mem_updateIds : o ∈ updateIds qs ↔ IsUpdate qs o := by
  simp only [updateIds, List.mem_toFinset, List.mem_map, Prod.exists, mem_updates, IsUpdate,
    exists_eq_right]

def constrained (g : DAG) (qs : List (Query (User m))) (c : Nat) (s : View) : View :=
  (updateIds qs).filter fun o ↦ (Cost.relevant g qs s o).value = true ∧ o ∉ g.past c

theorem mem_constrained : o ∈ constrained g qs c s ↔ o ∈ ctou g qs s ∧ o ∉ g.past c := by
  rw [constrained, Finset.mem_filter, mem_updateIds]
  exact ⟨fun h ↦ ⟨(Cost.relevant_true h.1).mp h.2.1, h.2.2⟩,
    fun h ↦ ⟨(ctou_seen h.1).2, (Cost.relevant_true (ctou_seen h.1).2).mpr h.1, h.2⟩⟩

def capacities (g : DAG) (qs : List (Query (User m))) : View :=
  (requested qs).biUnion fun d ↦
    (leaks qs).toFinset.biUnion fun z ↦
      (constrained g qs d z.2).image fun u ↦ (splitRows g qs d z.1 u).card

theorem mem_capacities : r ∈ capacities g qs ↔
    ∃ c x s o, SplitPair g qs c x s o ∧ (splitRows g qs c x o).card = r := by
  simp only [capacities, Finset.mem_biUnion, Prod.exists, mem_requested, List.mem_toFinset,
    mem_leaks, Finset.mem_image, mem_constrained]
  constructor
  · rintro ⟨d, asked, b, v, leak, u, ⟨frontier, sep⟩, eq⟩
    exact ⟨d, b, v, u, ⟨asked, leak, frontier, sep⟩, eq⟩
  · rintro ⟨d, b, v, u, pair, eq⟩
    exact ⟨d, pair.queried, b, v, pair.leaked, u, ⟨pair.frontier, pair.separate⟩, eq⟩

theorem capacity_bound (safe : BeePred g k qs) (mem : r ∈ capacities g qs) : k ≤ r := by
  obtain ⟨_, _, _, _, pair, rfl⟩ := mem_capacities.mp mem
  exact pair.bound safe

theorem window_iff_min (log : EntryLog g qs) (safe : BeePred g k qs)
    (used : (capacities g qs).Nonempty) (pos : 0 < r) :
    BeePred g r qs ↔ r ≤ (capacities g qs).min' used := by
  refine ⟨fun ok ↦ capacity_bound ok (Finset.min'_mem _ _), ?_⟩
  intro small
  exact log.resize safe pos fun _ _ _ _ pair ↦ small.trans (Finset.min'_le _ _
    (mem_capacities.mpr ⟨_, _, _, _, pair, rfl⟩))

theorem window_unrestricted (log : EntryLog g qs) (safe : BeePred g k qs)
    (empty : ¬ (capacities g qs).Nonempty) (pos : 0 < r) : BeePred g r qs :=
  log.resize safe pos fun _ _ _ _ pair ↦
    (empty ⟨_, mem_capacities.mpr ⟨_, _, _, _, pair, rfl⟩⟩).elim

def guaranteed (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  if used : (capacities g qs).Nonempty then
    outsideWallet M qs ((capacities g qs).min' used)
  else decide (walletLimits M qs = ∅)

theorem guaranteed_uniform (ok : guaranteed M g qs = true) : M.UniformWallet g qs := by
  rw [guaranteed] at ok
  split at ok
  · rename_i used
    have room := outsideWallet_iff.mp ok
    intro n safe
    have le := capacity_bound safe (Finset.min'_mem _ used)
    exact limits_iff.mpr fun b mem ↦ le.trans (limits_iff.mp room _ mem)
  · exact Mask.UniformWallet.unused (Finset.not_nonempty_iff_eq_empty.mpr
      (of_decide_eq_true ok))

theorem guaranteed_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    guaranteed M g qs = true ↔ M.UniformWallet g qs := by
  refine ⟨guaranteed_uniform, ?_⟩
  intro ok
  rw [guaranteed]
  split
  · rename_i used
    apply outsideWallet_iff.mpr
    apply limits_iff.mpr
    intro b mem
    obtain ⟨_, _, _, _, pair, le⟩ := (Mask.uniform_iff_forced log safe).mp ok b mem
    exact (Finset.min'_le _ _ (mem_capacities.mpr ⟨_, _, _, _, pair, rfl⟩)).trans le
  · rename_i unused
    rw [decide_eq_true_eq, ← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨b, mem⟩
    obtain ⟨_, _, _, _, pair, _⟩ := (Mask.uniform_iff_forced log safe).mp ok b mem
    exact unused ⟨_, mem_capacities.mpr ⟨_, _, _, _, pair, rfl⟩⟩

def guaranteedClear (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Bool :=
  guaranteed (rosterLeast g qs i) g qs

theorem guaranteedClear_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    guaranteedClear g qs i = true ↔ ∀ n, BeePred g n qs → walletClear g qs n i = true := by
  rw [guaranteedClear, guaranteed_iff log safe, ← uniformClear_iff, uniformClear, uniformWallet_iff]

theorem clear_of_guaranteed (ok : guaranteedClear g qs i = true) (safe : BeePred g k qs) :
    walletClear g qs k i = true :=
  outsideWallet_iff.mpr (guaranteed_uniform ok k safe)

end Proofs.BeeKEM.Security.Live.Wide.Select.Scan
