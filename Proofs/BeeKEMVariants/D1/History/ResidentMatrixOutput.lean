module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixRead
public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixEvaluate

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

open IdealSecret PPT Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q z : ℕ} {C : Type} {P : ℕ → Suite} {bits : ℕ → ℕ}
    {W : Wire P} {S : Setup P bits} {mm tt rr : ℕ → ℕ}
    (params : Frontier.Inputs S W mm tt rr)
    (tr : Trace Q (1+3*n+2*K) (P z).PK (P z).SK (Bits (bits z)) C)
    {tape : Embedding.Draws S z (Q*(1+3*n+2*K+1))}

variable (A : Board K n) (v : Fin n → Bool)
    (normal : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z tape)
    (positive : 0 < tr.k) (room : scanLength K n ≤ Q)

def afterRow (n : ℕ) (i : Fin K) := upfront K n + 2*n + i.val + 1

noncomputable def observed (i : Fin K) : Bool :=
  !(Recover.readAt params (run tr A v) (afterRow n i) (station K n) (real n i)).isSome

include normal honest positive room

theorem read_now (i : Fin K) :
    D1Resident.Exact params (run tr A v) (afterRow n i) (station K n)
      (real n i) (product A v i = false) := by
  have read := read_query params tr A v normal honest positive room
    (List.take_prefix (i.val+1) (List.finRange K)) i
  have mem : i ∈ (List.finRange K).take (i.val+1) := by
    rw [List.take_succ_eq_append_getElem (show i.val < (List.finRange K).length by simp)]
    exact List.mem_append_right _ (by simp)
  have le : i.val+1 ≤ K := i.isLt
  rw [trace_length,List.length_take,List.length_finRange,min_eq_left le,
    ← Nat.add_assoc] at read
  exact ⟨read.1.trans (and_iff_right mem),read.2⟩

theorem observed_eq : observed params tr A v = product A v := by
  funext i
  have ok := (read_now params tr A v normal honest positive room i).1
  unfold observed
  revert ok
  generalize (Recover.readAt params (run tr A v) (afterRow n i)
    (station K n) (real n i)).isSome = a
  generalize product A v i = b
  cases a <;> cases b <;> decide

theorem observed_eq_evaluation :
    (List.finRange K).map (observed params tr A v) = (evaluate K n (prepare A) v).1 := by
  rw [observed_eq params tr A v normal honest positive room,evaluate_eq]

end BeeKEMVariants.Dynamic.D1ResidentMatrix
