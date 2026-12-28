module

public import Proofs.BeeKEMVariants.D1.Simulation.TransportReview

@[expose] public section

namespace BeeKEMVariants.Dynamic.TransportReview

open Proofs.BeeKEM Proofs.BeeKEM.Variants.C1

variable {U : Type} [DecidableEq U] {g : History U} {s : View} {x y o : U}

theorem after_drops (live : x ∈ Roster.members g s) :
    ∃ j ∈ s, g.event j = .join x ∧
      ∀ i ∈ s, ∀ a, g.event i = .remove a x → i ∈ g.dag.past j := by
  obtain ⟨b,pre,cover,len⟩ := Threshold.witness
    (structuralDAG g.dag g.event) g.event (structuralView g.event s) x
  obtain ⟨j,mem,join⟩ := (Threshold.member_after pre len).mp (Roster.mem_members.mp live)
  obtain ⟨has,out⟩ := Finset.mem_sdiff.mp mem
  refine ⟨j,(Finset.mem_filter.mp has).1,join,?_⟩
  intro i hi a h
  have old : i ∈ Threshold.removals g.event (structuralView g.event s) x := by
    rw [Threshold.structural_removals]
    exact Finset.mem_filter.mpr ⟨hi,Boundary.target_eq.mpr ⟨a,h⟩⟩
  exact (Finset.mem_filter.mp (pre.before i (cover old) j has out)).1

def Separated (g : History U) (o : U) (group : U → ℕ) : Prop :=
  ∀ x y, x ≠ o → y ≠ o → group x ≠ group y →
    ∀ j ∈ g.seen, g.event j = .join x →
    ∀ k ∈ g.seen, g.event k = .join y → j < k →
      ∃ i ∈ g.dag.past k, ∃ a, g.event i = .remove a x ∧ j ∈ g.dag.past i

variable {group : U → ℕ}

theorem same_group (sep : Separated g o group) (sub : s ⊆ g.seen) (closed : g.dag.Closed s)
    (hx : x ∈ Roster.members g s) (hy : y ∈ Roster.members g s) (nx : x ≠ o) (ny : y ≠ o) :
    group x = group y := by
  obtain ⟨j,hj,vj,afterX⟩ := after_drops hx
  obtain ⟨k,hk,vk,afterY⟩ := after_drops hy
  rcases lt_trichotomy j k with lt | eq | gt
  · by_contra diff
    obtain ⟨i,hi,a,rm,prev⟩ := sep x y nx ny diff j (sub hj) vj k (sub hk) vk lt
    exact (g.dag.ranked prev).not_ge (g.dag.ranked (afterX i (closed k hk hi) a rm)).le
  · subst k
    exact congrArg group (Event.join.inj (vj.symm.trans vk))
  by_contra diff
  obtain ⟨i,hi,a,rm,prev⟩ := sep y x ny nx (Ne.symm diff) k (sub hk) vk j (sub hj) vj gt
  exact (g.dag.ranked prev).not_ge (g.dag.ranked (afterY i (closed j hj hi) a rm)).le

theorem three (sep : Separated g o group) (sub : s ⊆ g.seen) (closed : g.dag.Closed s)
    (pairs : ℕ → Finset U) (in_pair : ∀ x, x ≠ o → x ∈ pairs (group x))
    (small : ∀ t, (pairs t).card ≤ 2) : (Roster.members g s).card ≤ 3 := by
  by_cases solo : Roster.members g s ⊆ {o}
  · exact (Finset.card_le_card solo).trans (by simp)
  obtain ⟨y,hy,ny⟩ := Finset.not_subset.mp solo
  have ne : y ≠ o := fun h ↦ ny (Finset.mem_singleton.mpr h)
  have bound : Roster.members g s ⊆ insert o (pairs (group y)) := by
    intro x hx
    by_cases eq : x = o
    · exact Finset.mem_insert.mpr (.inl eq)
    have e := same_group sep sub closed hx hy eq ne
    exact Finset.mem_insert.mpr (.inr (e ▸ in_pair x eq))
  exact (Finset.card_le_card bound).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (small _)))

section Endpoints

structure Endpoint (U : Type) [DecidableEq U] {w : ℕ} (X Y : Finset (Fin w)) where
  state : Ledger.State U
  a : U
  b : U
  op : ℕ
  ctr : ℕ
  old : Fin w ↪ ℕ
  base : View
  index : state.index a ctr = some op
  posted : op ∈ state.hist.seen
  fresh : op ∉ state.hist.inbox b
  event : state.hist.event op = .update a
  live : Active state.hist.dag state.hist.event (state.hist.inbox b) b
  never : Threshold.removals state.hist.event (state.hist.inbox b) b = ∅
  apart : ∀ j, old j ∉ base
  past : state.hist.dag.past op = base ∪ X.map old
  inbox : state.hist.inbox b = base ∪ Y.map old

def Endpoint.allowed {w : ℕ} {X Y : Finset (Fin w)} (e : Endpoint U X Y) :=
  Ledger.delivery e.state e.a e.ctr e.b = some e.op

theorem Endpoint.iff_subset {w : ℕ} {X Y : Finset (Fin w)} (e : Endpoint U X Y) :
    e.allowed ↔ X ⊆ Y :=
  selection e.index e.posted e.fresh e.event e.live e.never e.apart e.past e.inbox

theorem Exchange.ledger {r w B : ℕ} (p : Exchange (Fin r → Finset (Fin w)))
    (test : ∀ X Y : Fin r → Finset (Fin w), ∀ t : Fin r, Endpoint U (X t) (Y t))
    (correct : ∀ X Y, p.accept X Y = true ↔ ∀ t, (test X Y t).allowed)
    (short : ∀ X, (p.trace X X).length ≤ B) :
    w*r ≤ B :=
  p.all (fun X Y ↦ (correct X Y).trans (forall_congr' fun t ↦ (test X Y t).iff_subset)) short

end Endpoints

end BeeKEMVariants.Dynamic.TransportReview
