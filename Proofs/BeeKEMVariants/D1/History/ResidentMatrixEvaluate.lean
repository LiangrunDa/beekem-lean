module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

noncomputable def prepare (A : Board K n) := execute (roles K n) (initial A)

noncomputable def sweep (n : ℕ) : List (Fin K) → Ledger.State (Users K n) →
    List Bool × Ledger.State (Users K n)
  | [], t => ([],t)
  | i :: order, t =>
    let q := query n i
    let rest := sweep n order (Ledger.step t q)
    (selectAnswer (Ledger.plan t q) :: rest.1,rest.2)

noncomputable def evaluate (K n : ℕ) (cache : Ledger.State (Users K n)) (v : Fin n → Bool) :=
  sweep n (List.finRange K) (Ledger.run cache (online K v))

variable (A : Board K n) (v : Fin n → Bool)

theorem sweep_eq (before rest : List (Fin K)) (once : (before ++ rest).Nodup) :
    sweep n rest (current A v before) =
      (rest.map (product A v),current A v (before ++ rest)) := by
  induction rest generalizing before with
  | nil => simp [sweep]
  | cons i tail ih =>
    have pair := List.nodup_append.mp once
    have unique := snapshot A v before pair.1
    have new : i ∉ before :=
      fun mem ↦ pair.2.2 i mem i (List.mem_cons_self ..) rfl
    have split : before ++ [i] ++ tail = before ++ i :: tail := by simp
    have step := ih (before ++ [i]) (split.symm ▸ once)
    rw [split,step_eq] at step
    simp only [sweep,unique.decision new,step,List.map_cons]
    cases product A v i <;> rfl

theorem evaluate_eq :
    evaluate K n (prepare A) v =
      ((List.finRange K).map (product A v),execute (roles K n) (complete A v)) := by
  have h := sweep_eq A v [] (List.finRange K) (List.nodup_finRange K)
  rw [evaluate,prepare,← run_online,complete,execute_trace]
  exact h

theorem current_bit (i : Fin K) :
    (evaluate K n (prepare A) v).1[i.val]? = some (product A v i) := by
  rw [evaluate_eq]
  simp

theorem many (vs : List (Fin n → Bool)) :
    (vs.map fun v ↦ (evaluate K n (prepare A) v).1) =
      vs.map fun v ↦ (List.finRange K).map (product A v) := by
  apply List.map_congr_left
  intro v _
  rw [evaluate_eq]

end BeeKEMVariants.Dynamic.D1ResidentMatrix
