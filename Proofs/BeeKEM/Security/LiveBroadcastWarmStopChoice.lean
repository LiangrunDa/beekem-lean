module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStop

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n p q r h u k : Nat}

variable (test : Test P) (width : Fin (m+1)) (r : Nat) (read : Reports P)

def clear (d p : Nat) :=
  ∀ j, d < j → j ≤ d+p → (signal test (read j)).value = false

def result (d p : Nat) := Rule.resolve read (turn test width r p (read (d+1))).value.erase d

theorem complete (d p : Nat) (none : clear test read d p) :
    result test width r read d p = ⟨d+p,group (Fin.last m) (r+1)⟩ := by
  induction p generalizing d with
  | zero => rfl
  | succ p ih =>
    have head := none (d+1) (by omega) (by omega)
    simp only [result, turn, head, Bool.false_eq_true, ↓reduceIte, Code.step, Code.erase, Rule.resolve]
    rw [show d+(p+1) = d+1+p by omega]
    exact ih _ (fun _ low high ↦ none _ (by omega) (by omega))

theorem earlier (d p : Nat) (notAll : ¬ clear test read d p) :
    ∃ j, d < j ∧ j ≤ d+p ∧ clear test read d (j-d-1) ∧
      (signal test (read j)).value = true ∧
      result test width r read d p = ⟨j-1,group width r⟩ := by
  induction p generalizing d with
  | zero => exact (notAll (fun _ lo hi ↦ by omega)).elim
  | succ p ih =>
    cases head : (signal test (read (d+1))).value with
    | true =>
      refine ⟨d+1, by omega, by omega, fun _ lo hi ↦ by omega, head, ?_⟩
      simp only [result, turn, head, ↓reduceIte, Code.erase, Rule.resolve, Nat.add_sub_cancel]
    | false =>
      have rest : ¬ clear test read (d+1) p := by
        intro same
        apply notAll
        intro j low high
        by_cases h : j = d+1
        · exact h.symm ▸ head
        · exact same j (by omega) (by omega)
      obtain ⟨j, lo, hi, old, now, done⟩ := ih _ rest
      refine ⟨j, by omega, by omega, ?_, now, ?_⟩
      · intro i low high
        by_cases h : i = d+1
        · exact h.symm ▸ head
        · exact old i (by omega) (by omega)
      · simp only [result, turn, head, Bool.false_eq_true, ↓reduceIte, Code.step,
          Code.erase, Rule.resolve]
        exact done

theorem value (d p k : Nat) :
    (0 < k ∧ k ≤ (result test width r read d p).last.late) ↔
      0 < k ∧ (k ≤ r ∨ k = r+1 ∧ clear test read d p) := by
  by_cases all : clear test read d p
  · rw [complete test width r read d p all]
    change (0 < k ∧ k ≤ r+1) ↔ _
    exact ⟨fun h ↦ ⟨h.1,if le : k ≤ r then .inl le else .inr ⟨by omega,all⟩⟩,
      fun h ↦ ⟨h.1,h.2.elim (fun _ ↦ by omega) (fun eq ↦ eq.1.le)⟩⟩
  · obtain ⟨_,_,_,_,_,eq⟩ := earlier test width r read d p all
    rw [eq]
    change (0 < k ∧ k ≤ r) ↔ _
    simp only [all, and_false, or_false]

theorem eval (keys : Common.Route.Initial P (m+1)) (p : Nat) :
    outcome (program test width r p).opening.plan keys read = result test width r read 0 p := rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
