module

public import Proofs.BeeKEM.Security.GeneralWalletLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open List

variable {U : Type} {front qs : List (Query U)} {g d : DAG} {i j c : Nat}
    {u x : U} {s : View}

def generated (qs : List (Query U)) : View :=
  ((Roster.events qs).map Prod.fst).toFinset.filter (0 < ·)

theorem mem_generated : i ∈ generated qs ↔ 0 < i ∧ ∃ e, (i,e) ∈ Roster.events qs := by
  rw [generated,Finset.mem_filter,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨⟨i,e⟩,mem,rfl⟩,pos⟩
    exact ⟨pos,e,mem⟩
  rintro ⟨pos,e,mem⟩
  exact ⟨⟨(i,e),mem,rfl⟩,pos⟩

structure StableLog (g d : DAG) (front qs : List (Query U)) : Prop where
  «prefix» : front <+: qs
  positive : ∀ i ∈ generated front, 0 < i
  same : ∀ i ∈ generated front, g.past i = d.past i
  closed : d.Closed (generated front)
  events : ∀ i ∈ generated front, ∀ e, (i,e) ∈ Roster.events qs → (i,e) ∈ Roster.events front
  leak : ∀ x s, Query.compromise x s ∈ front → s ⊆ generated front
  challenge : ∀ u c i, Query.challenge u c i ∈ front → 0 < i → i ∈ generated front

namespace StableLog

variable (h : StableLog g d front qs)
include h

theorem update (old : i ∈ generated front) (up : Query.update x i ∈ qs) :
    Query.update x i ∈ front :=
  Roster.update_log.mp (h.events i old _ (Roster.update_log.mpr up))

theorem isUpdate (old : i ∈ generated front) (up : IsUpdate qs i) : IsUpdate front i := by
  obtain ⟨u,mem⟩ := up
  exact ⟨u,h.update old mem⟩

theorem at_event (old : i ∈ generated front) : d.atEvent i ⊆ generated front :=
  d.event_subset h.closed old

theorem same_zero (old : i = 0 ∨ i ∈ generated front) : g.past i = d.past i := by
  rcases old with rfl | old
  · ext l
    exact ⟨fun m ↦ (Nat.not_lt_zero _ (g.ranked m)).elim,
      fun m ↦ (Nat.not_lt_zero _ (d.ranked m)).elim⟩
  exact h.same i old

theorem challenge_same (asked : Query.challenge u c i ∈ front) : g.past i = d.past i :=
  h.same_zero (or_iff_not_imp_left.mpr fun pos ↦ h.challenge _ _ _ asked (Nat.pos_of_ne_zero pos))

theorem challenge_old (asked : Query.challenge u c i ∈ front) (prior : j ∈ d.past i) :
    j ∈ generated front :=
  h.closed i (h.challenge _ _ _ asked ((Nat.zero_le j).trans_lt (d.ranked prior))) prior

theorem leaked_old (leak : Query.compromise x s ∈ front) (seen : i ∈ s) (prior : j ∈ d.atEvent i) :
    j ∈ generated front :=
  h.at_event (h.leak _ _ leak seen) prior

end StableLog

end Proofs.BeeKEM.Security.Live.Agreement
