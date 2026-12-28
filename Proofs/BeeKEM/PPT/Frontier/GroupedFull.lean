module

public import Proofs.BeeKEM.PPT.Frontier.GroupedBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Grouped

open Live Live.Wide Live.Wide.Select Levels Levels.Online

private theorem labels {M : Nat} (c : Index) (d : Nat) (l : List (Query (User M))) :
    ∃ g : Nat → Nat, ∀ (k : Nat) (I J : Finset Nat),
      (∀ n, d ≤ n → n < d + l.length → (n ∈ J ↔ g n ∈ I)) →
      ScreenLog.project (mask c k I) d l = ScreenLog.project (Polar.mask _ k J) d l := by
  induction l generalizing d with
  | nil => exact ⟨fun _ ↦ 0, fun _ _ _ _ ↦ rfl⟩
  | cons e l ih =>
    obtain ⟨g, tail⟩ := ih (d+1)
    let user := match e with
      | .compromise x _ => x.val
      | _ => 0
    refine ⟨fun n ↦ if n = d then c d user else g n, ?_⟩
    intro k I J matchAt
    have first : d ∈ J ↔ c d user ∈ I := by
      simpa only [ite_true] using matchAt d le_rfl (by simp)
    have rest : ∀ n, d+1 ≤ n → n < d+1+l.length → (n ∈ J ↔ g n ∈ I) := by
      intro n le lt
      simpa only [ite_eq_right (show n ≠ d by omega)] using
        matchAt n (by omega) (by simp only [List.length_cons]; omega)
    rw [ScreenLog.project, ScreenLog.project, tail k I J rest]
    cases e <;> try rfl
    rename_i x s
    change d ∈ J ↔ c d x.val ∈ I at first
    by_cases keep : c d x.val ∈ I <;> simp [ScreenLog.send, mask, Polar.mask, first, keep]

private theorem positions {M : Nat} (c : Index) (k : Nat) (t : Transcript (User M)) :
    ∃ g : Nat → Nat, ∀ I : Finset Nat,
      ScreenLog.masked (mask c k I) t =
        ScreenLog.masked (Polar.mask _ k ((Finset.range t.log.length).filter fun j ↦ g j ∈ I)) t := by
  obtain ⟨g, eq⟩ := labels c 0 t.log
  refine ⟨g, fun I ↦ ?_⟩
  unfold ScreenLog.masked
  rw [eq k I ((Finset.range t.log.length).filter fun j ↦ g j ∈ I) ?_]
  intro j _ lt
  rw [Nat.zero_add] at lt
  simp only [Finset.mem_filter, Finset.mem_range, lt, true_and]

theorem same {M : Nat} (c : Index) (k : Nat) (t : Transcript (User M)) (I : Finset Nat) :
    OperationTrace.Same (ScreenLog.masked (mask c k I) t) t := by
  obtain ⟨_, eq⟩ := positions c k t
  rw [eq]
  exact Influence.same _ _ _

theorem projected_full {M Q h : Nat} (hh : 0 < h) (c : Index) (k : Nat) (pos : 0 < k)
    (i : Wide.Slot Q) (t : Transcript (User M)) (I : Finset Nat) :
    Cuts.Full hh k i (ScreenLog.masked (mask c k I) t) ↔
      TracePlan.Feasible h i t ∧
      ∀ x ∈ I, Cuts.Full hh k i (ScreenLog.masked (mask c k {x}) t) := by
  obtain ⟨g, eq⟩ := positions c k t
  have step (J : Finset Nat) :
      Cuts.Full hh k i (ScreenLog.masked (mask c k J) t) ↔
        TracePlan.Feasible h i t ∧
        ∀ j ∈ Finset.range t.log.length, g j ∈ J →
          Cuts.Full hh k i (ScreenLog.masked (Polar.mask _ k {j}) t) := by
    rw [eq, Influence.projected_full hh k pos]
    simp only [Finset.mem_filter, and_imp]
  simp only [step, Finset.mem_singleton]
  constructor
  · rintro ⟨ready, all⟩
    refine ⟨ready, fun x hx ↦ ⟨ready, ?_⟩⟩
    rintro j hj rfl
    exact all j hj hx
  · rintro ⟨ready, each⟩
    exact ⟨ready, fun j hj mem ↦ (each _ mem).2 j hj rfl⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Grouped
