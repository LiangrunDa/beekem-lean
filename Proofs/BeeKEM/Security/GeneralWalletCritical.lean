module

public import Proofs.BeeKEM.Security.GeneralWalletThreshold

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Scan

open Timing

variable {m q k r c o : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {M : Mask m q} {i : Slot q}

theorem issuedAfter_bound : issuedAfter qs s x r ≤ qs.length := by
  have sub : personalEvents qs s x ⊆ (qs.filterMap Query.qtoop).toFinset := by
    intro j mem
    rw [List.mem_toFinset, List.mem_filterMap]
    rcases (mem_personalEvents.mp mem).2 with ⟨a, add⟩ | up
    · exact ⟨_, add, rfl⟩
    · exact ⟨_, up, rfl⟩
  exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card sub).trans
    ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)))

theorem limit_bound (mem : r ∈ walletLimits M qs) : r ≤ qs.length := by
  obtain ⟨b, v, _, hit⟩ := mem_walletLimits.mp mem
  rcases mem_walletLimitsAt.mp hit with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact later_le.trans issuedAfter_bound
  · exact issuedAfter_bound

theorem capacity_le (mem : r ∈ capacities g qs) : r ≤ qs.length := by
  obtain ⟨d, b, v, u, _, rfl⟩ := mem_capacities.mp mem
  have sub : splitRows g qs d b u ⊆ (qs.filterMap Query.qtoop).toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, (mem_splitRows.mp hj).2.1, rfl⟩)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans
    (List.length_filterMap_le _ _))

def critical (g : DAG) (qs : List (Query (User m))) : Nat :=
  if used : (capacities g qs).Nonempty then (capacities g qs).min' used else qs.length+1

theorem critical_bound : critical g qs ≤ qs.length+1 := by
  rw [critical]
  split
  · exact Nat.le_succ_of_le (capacity_le (Finset.min'_mem _ _))
  · exact le_rfl

theorem critical_safe (log : EntryLog g qs) (safe : BeePred g k qs) :
    BeePred g (critical g qs) qs := by
  rw [critical]
  split
  · rename_i used
    by_cases pos : 0 < (capacities g qs).min' used
    · exact (window_iff_min log safe used pos).mpr le_rfl
    · have eq : k = (capacities g qs).min' used :=
        le_antisymm (capacity_bound safe (Finset.min'_mem _ _))
          ((Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _))
      exact eq ▸ safe
  · rename_i empty
    exact window_unrestricted log safe empty (Nat.succ_pos _)

theorem critical_uniform (ok : M.OutsideWallet qs (critical g qs)) :
    M.UniformWallet g qs := by
  intro n safe
  apply limits_iff.mpr
  intro b mem
  have enough := limits_iff.mp ok b mem
  rw [critical] at enough
  split at enough
  · exact (capacity_bound safe (Finset.min'_mem _ _)).trans enough
  · exact ((limit_bound mem).not_gt enough).elim

theorem critical_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    M.OutsideWallet qs (critical g qs) ↔ M.UniformWallet g qs :=
  ⟨critical_uniform, fun all ↦ all _ (critical_safe log safe)⟩

theorem clear_of_critical (ok : walletClear g qs (critical g qs) i = true)
    (safe : BeePred g k qs) : walletClear g qs k i = true :=
  outsideWallet_iff.mpr (critical_uniform (outsideWallet_iff.mp ok) _ safe)

theorem critical_clear_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    walletClear g qs (critical g qs) i = true ↔ ∀ n, BeePred g n qs → walletClear g qs n i = true :=
  ⟨fun ok _ h ↦ clear_of_critical ok h, fun all ↦ all _ (critical_safe log safe)⟩

theorem critical_eq_guaranteed (log : EntryLog g qs) (safe : BeePred g k qs) :
    walletClear g qs (critical g qs) i = guaranteedClear g qs i := by
  apply Bool.eq_iff_iff.mpr
  rw [critical_clear_iff log safe, guaranteedClear_iff log safe]

end Proofs.BeeKEM.Security.Live.Wide.Select.Scan
