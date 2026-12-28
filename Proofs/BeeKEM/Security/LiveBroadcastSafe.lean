module

public import Proofs.BeeKEM.Security.LiveBroadcastLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave

variable {U : Type} {P : Suite}

variable [DecidableEq U] {a b u x : U} {xs : List U} {p r k i j : Nat}
    {I : Public.Inputs U P} {g d : Public.Group U P} {watch : Watch}

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "z" => rolled I r d (us)
local notation "qs" => log a b xs p r watch (z)

structure Reached (P : Suite) (a b : U) (xs : List U) (p r : Nat) (watch : Watch)
    (dag : DAG) (hist : List (Query U)) : Prop where
  unique : (a :: b :: xs).Nodup
  shape : ∃ final : Public.Group U P, hist = log a b xs p r watch final ∧
    ∀ u i, (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) →
      ∀ x ∈ a :: b :: xs, i ∈ final.inbox x
  early : ∀ j, 0 < j → j ≤ p+1 → observe p watch j = true →
    Query.update a j ∈ hist ∧ Query.compromise a (earlyView j) ∈ hist ∧
    j ∈ ctou dag hist (earlyView j)
  common : ∃ v, p+3 ∈ v ∧
    ∀ u i, (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) → i ∉ v ∧ dag.past i = v
  recovery : Query.update a (p+3) ∈ hist ∧ dag.past (p+3) = Finset.Ico 1 (p+3)
  predicate : ∀ k, BeePred dag k hist ↔ 0 < k ∧ k ≤ r

namespace Timeline

variable (h : Timeline I a b xs p g d)
include h

theorem safe (pos : 0 < k) (le : k ≤ r) : BeePred (z).net.dag k qs := by
  intro y c num ask who s leak o ho
  have hit : (y,num) ∈ (us).zipIdx e := (entries h.prepared.distinct ask).1
  rcases entries h.prepared.distinct leak with ⟨rfl, j, _, bound, _, rfl⟩ | ⟨inside, rfl⟩
  · right; left
    refine ⟨p+3, recovered, ?_, Finset.mem_insert_of_mem ?_⟩
    · rw [h.repair_past r]
      have seen := Finset.mem_Ico.mp (ctou_seen ho).1
      exact Finset.mem_Ico.mpr (by omega)
    · rw [h.prior r hit]
      exact h.prepared.active
  · obtain ⟨lo, done, sent⟩ := h.rotated r inside watch
    exact .inl (done.window.forward sent pos le (h.joined.sent _ _ hit).1 ho)

theorem exact_window : BeePred (z).net.dag k qs ↔ 0 < k ∧ k ≤ r := by
  refine ⟨fun pred ↦ ?_, fun ok ↦ h.safe ok.1 ok.2⟩
  let t := (us).length - 1
  have lt : t < (us).length := by simp [t]
  have lastOne := item e lt
  have updates : Query.challenge (us)[t] (counter a e (us)[t]) (e+t) ∈ qs ∧
      Query.update (us)[t] (e+t) ∈ qs := sent lastOne
  have leak : Query.compromise a ((z).inbox a) ∈ qs := exposed List.mem_cons_self
  have got := h.all_seen r lastOne List.mem_cons_self
  obtain ⟨o, ho, above⟩ := ctou_covers (g := (z).net.dag) got ⟨_, updates.2⟩
  have classified := pred.classify updates.1 leak ho
  obtain ⟨pos, _, chain, first, last⟩ := classified.1.mp
    ((Finset.mem_insert.mp above).resolve_left classified.2.2.2)
  have enough := chain.many_after ((z).localClosed a) (ctou_seen ho).1 pos last first
  obtain ⟨lo, done, _⟩ := h.rotated r (x := a) List.mem_cons_self watch
  have sub : ((rotations qs ((z).inbox a) a).filter (e+t < ·)) ⊆ Finset.Ico lo (lo+r) := by
    intro number mem
    obtain ⟨rot, gt⟩ := Finset.mem_filter.mp mem
    have inbox := (mem_rotations.mp rot).1
    rw [done.window.view] at inbox
    refine (Finset.mem_union.mp inbox).resolve_left fun hd ↦ ?_
    have small : number < d.rank := lt_nextId hd
    rw [h.joined.rank] at small
    unfold t at gt
    omega
  exact ⟨pos, by simpa using enough.trans (Finset.card_le_card sub)⟩

theorem reached : Reached P a b xs p r watch (z).net.dag qs := by
  refine ⟨h.prepared.distinct, ⟨_, rfl, fun _ _ hit _ mem ↦ h.all_seen r hit mem⟩,
    ?_, ⟨g.seen, h.prepared.active, fun u i hit ↦
      ⟨(h.joined.sent u i hit).2.1, h.prior r hit⟩⟩,
    ⟨recovered, h.repair_past r⟩, fun _ ↦ h.exact_window⟩
  intro j pos le captured
  refine ⟨(early_mem pos le).1, (early_mem pos le).2 captured, ?_⟩
  apply head_update_mem _ ⟨a, (early_mem pos le).1⟩
  refine ⟨Finset.mem_Ico.mpr (by omega), fun i hi past ↦ ?_⟩
  have upper := (Finset.mem_Ico.mp hi).2
  have lower := (z).net.dag.ranked past
  omega

end Timeline

namespace Reached

variable {hist : List (Query U)} {dag : DAG} (h : Reached P a b xs p r watch dag hist)
include h

theorem count : challengeCount hist = (us).length := by
  obtain ⟨_, rfl, _⟩ := h.shape
  exact Broadcast.count h.unique

theorem event (hit : (u,i) ∈ (us).zipIdx e) :
    Query.challenge u (counter a e u) i ∈ hist ∧ Query.update u i ∈ hist := by
  obtain ⟨_, rfl, _⟩ := h.shape
  exact sent hit

theorem delivered (fromUser : u ∈ us) (toUser : x ∈ us) (ne : x ≠ u) :
    Query.deliver u (counter a e u) x ∈ hist := by
  obtain ⟨_, rfl, _⟩ := h.shape
  exact Broadcast.delivered h.unique fromUser toUser ne

theorem compromised (inside : x ∈ us) :
    ∃ s, Query.compromise x s ∈ hist ∧ ∀ u i, (u,i) ∈ (us).zipIdx e → i ∈ s := by
  obtain ⟨final, rfl, all⟩ := h.shape
  exact ⟨final.inbox x, exposed inside, fun _ _ hit ↦ all _ _ hit _ inside⟩

theorem parallel (left : (u,i) ∈ (us).zipIdx e) (right : (x,j) ∈ (us).zipIdx e) (ne : i ≠ j) :
    Concurrent dag i j := by
  obtain ⟨_, _, common⟩ := h.common
  rw [Concurrent, (common u i left).2, (common x j right).2]
  exact ⟨ne, (common _ _ left).1, (common _ _ right).1⟩

theorem healed (pos : 0 < j) (le : j ≤ p+1) (hit : (u,i) ∈ (us).zipIdx e) :
    PCS dag hist i a j := by
  obtain ⟨_, seen, common⟩ := h.common
  refine ⟨p+3, h.recovery.1, ?_, Finset.mem_insert_of_mem ?_⟩
  · rw [h.recovery.2]
    exact Finset.mem_Ico.mpr (by omega)
  · rw [(common _ _ hit).2]
    exact seen

end Reached

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
