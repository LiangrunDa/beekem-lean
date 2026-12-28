module

public import Proofs.BeeKEM.Probability
public import Proofs.BeeKEM.Security.NetworkDepth

@[expose] public section

namespace Proofs.BeeKEM

open Security MeasureTheory
open scoped ENNReal

variable {U : Type} {P : Suite} {t : Tree U P}

theorem Tree.target_count (h : t.Perfect) (d : P.PK) :
    (Version.targets d t.resolve).length ≤ 2 ^ t.depth := by
  have le : t.resolve.length ≤ 2 ^ t.depth := by
    induction t with
    | node a b w ia ib =>
      have hl := ia h.1
      have hr := ib h.2.1
      rw [Tree.depth, Nat.pow_succ]
      rw [← h.2.2] at hr
      match w with
      | [_] =>
        have := Nat.pow_pos (by decide : 0 < 2) (n := a.depth)
        simp only [Tree.resolve, List.length_cons, List.length_nil]
        omega
      | [] | _ :: _ :: _ =>
        simp only [Tree.resolve, List.length_append]
        omega
    | _ => simp [Tree.resolve, Tree.depth]
  unfold Version.targets
  split
  · exact Nat.pow_pos (by decide)
  · exact le

variable [DecidableEq U]

theorem Tree.plan_checks_lt (h : t.Perfect) (K : Keys P) (u : U) (τ : Tape P) :
    (t.plan K u τ).checks.length < 2 ^ t.depth := by
  induction t with
  | node a b w ia ib =>
    have e := h.2.2
    rw [Tree.depth, Nat.pow_succ, Tree.plan]
    split
    · have side := Tree.target_count h.1 (τ.dummy (a.depth + 1))
      have sub := ib h.2.1
      rw [← e] at sub
      simp only [Plan.extend, List.length_append, Version.trials, List.length_map]
      omega
    · have side := Tree.target_count h.2.1 (τ.dummy (a.depth + 1))
      have sub := ia h.1
      rw [← e] at side
      simp only [Plan.extend, List.length_append, Version.trials, List.length_map]
      omega
  | _ => exact Nat.zero_lt_one

theorem Network.checks_le {N : Network U P} {s : View} {n : Nat} (hn : addCountOn N s ≤ n)
    (K : Keys P) (u : U) (τ : Tape P) :
    ((N.materialize s).plan K u τ).checks.length ≤ 2 * n + 1 := by
  have step := Tree.plan_checks_lt (materialize_fits N s).perfect K u τ
  have hd := (depth_materialize N s).trans (Nat.clog_mono_right _ (Nat.add_le_add_right hn 2))
  have size := step.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have prev := Nat.pow_pred_clog_lt_self 2 (show 1 < n + 2 by omega)
  have pos := Nat.clog_pos (by decide : 1 < 2) (show 1 < n+2 by omega)
  rw [← Nat.succ_pred_eq_of_pos pos, Nat.pow_succ] at size
  omega

namespace Network

variable {N : Network U P} {s : View} {K : Keys P} {ops : Nat → Action U P} {n : Nat}

def isUpdate (N : Network U P) (i : Nat) : Bool :=
  match N.msg i with
  | .update .. => true
  | _ => false

def updatesOn (N : Network U P) (s : View) : Nat := s.sort.countP N.isUpdate

theorem trials_le (hc : N.dag.Closed s) (hh : N.Honest K ops s) (hn : addCountOn N s ≤ n) :
    (N.trials K ops s).length ≤ N.updatesOn s * (2*n+1) := by
  let calls := fun i ↦ (ops i).checks K (N.materialize (N.dag.past i))
  have bound (l : List Nat) (sub : ∀ i ∈ l, i ∈ s) :
      (l.flatMap calls).length ≤ l.countP N.isUpdate * (2*n+1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi := sub i (by simp)
      have tail := ih (fun j hj ↦ sub j (List.mem_cons_of_mem i hj))
      rw [List.flatMap_cons, List.length_append, List.countP_cons, Nat.add_mul, Nat.add_comm]
      refine Nat.add_le_add tail ?_
      simp only [calls, isUpdate, (hh i hi).2]
      cases ops i with
      | update u τ =>
        simpa [Action.send, Action.checks] using
          checks_le ((addCountOn_mono (hc i hi)).trans hn) K u τ
      | _ => exact Nat.zero_le _
  exact bound s.sort fun _ h ↦ (Finset.mem_sort _).mp h

end Network

namespace Sample

def Within (w : Sample U P) (m n : Nat) : Prop :=
  w.net.updatesOn w.seen ≤ m ∧ addCountOn w.net w.seen ≤ n

theorem calls_le {w : Sample U P} {m n : Nat} (budget : w.Within m n) :
    w.calls.length ≤ m * (2*n+1) :=
  (Network.trials_le w.closed w.honest budget.2).trans (Nat.mul_le_mul_right _ budget.1)

theorem operation_failure_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (run : Ω → Sample U P) (m n : Nat) (ε : ℝ≥0∞)
    (budget : ∀ ω, (run ω).Within m n)
    (se : ∀ j < m * (2*n+1), μ {ω | (run ω).ErrorAt j} ≤ ε) :
    μ {ω | ¬ (run ω).Correct} ≤ (m : ℝ≥0∞) * (2*n+1) * ε := by
  simpa using failure_bound μ run _ ε (fun ω ↦ calls_le (budget ω)) se

theorem operation_failure_negligible {Ω : Nat → Type*} [∀ z, MeasurableSpace (Ω z)]
    {S : Nat → Suite} (μ : ∀ z, Measure (Ω z)) (run : ∀ z, Ω z → Sample U (S z))
    (m n : Nat → Nat) (ε : Nat → ℝ≥0∞) (budget : ∀ z ω, (run z ω).Within (m z) (n z))
    (se : ∀ z j, j < m z * (2*n z+1) → μ z {ω | (run z ω).ErrorAt j} ≤ ε z)
    (updates : ∃ a z₀ : Nat, ∀ z ≥ z₀, m z ≤ z ^ a)
    (adds : ∃ b z₀ : Nat, ∀ z ≥ z₀, n z ≤ z ^ b) (small : Negligible ε) :
    Negligible (fun z ↦ μ z {ω | ¬ (run z ω).Correct}) := by
  refine failure_negligible μ run (fun z ↦ m z * (2*n z+1)) ε
    (fun z ω ↦ calls_le (budget z ω)) se ?_ small
  obtain ⟨a, i, hi⟩ := updates
  obtain ⟨b, j, hj⟩ := adds
  refine ⟨a + (b+1), max 3 (max i j), fun z hz ↦ ?_⟩
  obtain ⟨h₃, hz⟩ := max_le_iff.mp hz
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hz
  rw [Nat.pow_add, Nat.pow_succ]
  apply Nat.mul_le_mul (hi z h₁)
  have pos : 0 < z ^ b := Nat.pow_pos (by omega)
  have le := hj z h₂
  have scale := Nat.mul_le_mul_left (z ^ b) h₃
  omega

end Sample

end Proofs.BeeKEM
