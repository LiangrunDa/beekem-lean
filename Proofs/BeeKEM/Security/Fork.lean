module

public import Proofs.BeeKEM.Security.Rounds
public import Proofs.BeeKEM.Examples

@[expose] public section

namespace Proofs.BeeKEM.Examples

open Appendix Security

def log : List (Query Bool) :=
  [.add false true 0, .update false 1, .update true 2,
    .challenge false 3 1, .compromise true (net.dag.atEvent 2)]

theorem cfs_log : BeePred net.dag 1 log := by
  intro x ctr c hc y s hy o ho
  simp [log] at hc hy
  obtain ⟨rfl, rfl, rfl⟩ := hc
  obtain ⟨rfl, rfl⟩ := hy
  obtain ⟨hs, u, hu⟩ := ctou_seen ho
  have he : o = 2 := by
    simp [net, DAG.atEvent, graph] at hs
    simp [log] at hu
    grind
  subst o
  have con : Concurrent net.dag 1 2 := by simp [Concurrent, net, graph]
  right
  right
  refine ⟨by decide, fun _ ↦ 2, ⟨fun _ ↦ by simp [log], ?_⟩,
    Finset.mem_insert_self _ _, con, con⟩
  intro i j lt
  omega

theorem snapshots : Snapshots net log seen where
  subset x s h := by
    simp [log] at h
    obtain ⟨rfl, rfl⟩ := h
    exact net.dag.event_subset closed (by simp [seen])
  closed x s h := by
    simp [log] at h
    obtain ⟨rfl, rfl⟩ := h
    exact net.dag.event_closed _
  records i hi x := by
    simp [seen] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp [log, net, events, Action.send, Message.Rotates]
  ordered x i j hu hv := by
    simp [log] at hu hv
    have eq : i = j := by grind
    exact .inl (eq ▸ Finset.mem_insert_self _ _)
  seenUpdate x s h := by
    simp [log] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨2, Finset.mem_insert_self _ _, true, by simp [log]⟩
  initBefore x i j hi hj h₁ h₂ := by
    simp [seen] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [net, events, Action.send, Message.Adds, Message.Rotates] at h₁ h₂ ⊢

private def slot : model.PK → Slot Bool
  | 0 => .person false 0
  | 1 => .person true 1
  | 2 => .person false 2
  | 4 => .layer 1 1
  | 5 => .spare 1 1
  | 6 => .layer 1 0
  | 7 => .spare 1 2
  | 10 => .person true 3
  | 12 => .layer 2 1
  | 13 => .spare 2 1
  | 14 => .layer 2 0
  | 15 => .spare 2 2
  | _ => .layer 0 0

private theorem slot_unique (p : model.PK) (a : Slot Bool) (h : IssuedAt net events seen p a) :
    slot p = a := by
  cases a with
  | person x n =>
    obtain ⟨hn, he⟩ := h
    cases x
    · rw [show net.issued seen false = {2, 0} by decide] at hn
      simp at hn
      rcases hn with rfl | rfl <;> cases he <;> rfl
    · rw [show net.issued seen true = {3, 1} by decide] at hn
      simp at hn
      rcases hn with rfl | rfl <;> cases he <;> rfl
  | layer i d =>
    obtain ⟨hi, v, e, rfl⟩ := h
    have len : d < (net.msg i).versions.length := (List.getElem?_eq_some_iff.mp e).choose
    simp [seen] at hi
    rcases hi with rfl | rfl | rfl
    · exact (Nat.not_lt_zero _ len).elim
    all_goals
      change d < 2 at len
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> cases e <;> rfl
  | spare i d =>
    obtain ⟨hi, u, τ, hu, pos, hd, rfl⟩ := h
    rw [before] at hd
    simp [seen] at hi
    rcases hi with rfl | rfl | rfl
    · contradiction
    all_goals
      change d ≤ 2 at hd
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> cases hu <;> rfl

theorem fresh : Fresh net events seen :=
  fun p a b ha hb ↦ (slot_unique p a ha).symm.trans (slot_unique p b hb)

theorem fork_checked : Checked net seen (net.materialize seen) := by
  have h0 : net.dag.prior seen = {0} := by decide
  have hb : net.dag.batch seen = {1, 2} := by decide
  have joint : Joint net seen := by
    intro i hi
    rw [hb] at hi
    simp at hi
    rw [h0]
    rcases hi with rfl | rfl <;> exact ⟨rfl, _, _, _, rfl⟩
  have start : Rounds net (net.dag.prior seen) := by
    rw [h0, show ({0} : View) = net.dag.atEvent 0 by simp [net, DAG.atEvent, graph]]
    exact .event 0 .empty
  exact (Rounds.updates fork joint start).checked (Finset.Subset.refl _) honest fresh

theorem disclosed :
    Exposed net log 1 10 ∧ OtherGroup net seen 1 14 := by
  refine ⟨⟨true, net.dag.atEvent 2, by simp [log], ?_⟩,
    ⟨2, by simp [seen], by decide, _, rfl, rfl⟩⟩
  have issued : net.issued (net.dag.atEvent 2) true = {3, 1} := by decide
  rw [Network.archive, Retention.keep, issued, Finset.sort_insert _ (by simp) (by decide),
    Finset.sort_singleton]
  exact List.mem_singleton_self _

theorem cross_fork :
    ¬ Knows (broadcasts net seen) (Disclosed net log 1 seen 1) 6 := by
  have seq : Sequential net.dag (net.dag.past 1) := by
    simp [Sequential, net, graph]
  have h := cfs_log.symbolic_sequential snapshots closed honest fresh
    (show Query.challenge false 3 1 ∈ log by simp [log]) (by simp [seen])
    (show events 1 = .update false (tape 2) from rfl) seq
  rw [before] at h
  exact h

end Proofs.BeeKEM.Examples
