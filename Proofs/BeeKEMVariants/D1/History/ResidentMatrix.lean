module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixOutput
public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixSource

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

theorem address_unique (K n : ℕ) : Function.Injective (schedule K n).addr := by
  intro i j eq
  apply (schedule K n).old.injective
  have ii := (schedule K n).indexed i
  rw [eq,(schedule K n).indexed j] at ii
  exact (Option.some.inj ii).symm

theorem online_unique (K : ℕ) (v : Fin n → Bool) : (online K v).Nodup := by
  apply List.Nodup.map _ (stream_nodup v)
  intro i j eq
  have pair := Request.deliver.inj eq
  exact address_unique K n (Prod.ext pair.1 pair.2.1)

theorem old_unique (K : ℕ) (v : Fin n → Bool) :
    ((stream v).map (schedule K n).old).Nodup :=
  (stream_nodup v).map (schedule K n).old.injective

theorem Snapshot.paid {A : Board K n} {v : Fin n → Bool} {order : List (Fin K)}
    (s : Snapshot A v order) (i : Fin K) :
    let g := (current A v order).hist
    Policy.paid g.dag g.event (g.inbox (station K n)) (station K n) (real n i) = true ↔
      product A v i = false := by
  dsimp only
  rw [Policy.paid,decide_eq_true_eq]
  constructor
  · intro all
    rw [← subset_iff]
    intro j hj
    have mem : (schedule K n).old j ∈ (current A v order).hist.dag.past (real n i) := by
      rw [(posted A v order i).past]
      exact Finset.mem_union_right _ (Finset.mem_map_of_mem (schedule K n).old hj)
    exact List.mem_toFinset.mpr ((s.old j).mp (all _ mem (Policy.active_iff.mpr (s.old_auth j).member)))
  exact fun yes _ mem _ ↦ (s.subset i).mpr yes mem

theorem Snapshot.readiness {A : Board K n} {v : Fin n → Bool} {order : List (Fin K)}
    (s : Snapshot A v order) {i : Fin K} (new : i ∉ order) :
    Ready (current A v order).hist (real n i) (station K n) ↔ product A v i = false := by
  rw [← s.admits_row new,Ledger.delivery_iff]
  exact (and_iff_right (posted A v order i).index).symm

structure Evaluation (A : Board K n) (v : Fin n → Bool) : Prop where
  updates : Accepted (prepare A) (online K v)
  length : (online K v).length = 2*n
  distinct : (online K v).Nodup
  actual : D1Resident.AtStation (schedule K n) (selections A) (stream v)
  single : ∀ i : Fin K,
    (transcript A v i).length = oneLength K n ∧
    (Ledger.delivery (readyState A v) ((roles K n).a i) ((schedule K n).num i)
      (station K n) = some (real n i) ↔ product A v i = false)
  result : evaluate K n (prepare A) v =
    ((List.finRange K).map (product A v),execute (roles K n) (complete A v))
  count : (complete A v).length = upfront K n + 2*n + K
  published : (execute (roles K n) (complete A v)).hist.seen.card = events K n
  prefixes : ∀ qs, List.IsPrefix qs (complete A v) →
    Small (execute (roles K n) qs).hist ∧
      Clean (execute (roles K n) qs).hist (execute (roles K n) qs).hist.seen (station K n)
  rows : ∀ i : Fin K,
    Ledger.plan (execute (roles K n) (trace A v ((List.finRange K).take i.val))) (query n i) =
      (if product A v i = false then .receive (station K n) (real n i) else .deny) ∧
    (real n i ∈ (execute (roles K n) (complete A v)).hist.inbox (station K n) ↔
      product A v i = false)

theorem evaluation (A : Board K n) (v : Fin n → Bool) : Evaluation A v :=
  ⟨updates_ok A v,online_length v K,online_unique K v,input_ok A v,
    fun i ↦ ⟨transcript_length A v i,row_iff A v i⟩,evaluate_eq A v,complete_length A v,
    trace_count A v _ (List.nodup_finRange K),
    fun _ pre ↦ trace_small A v _ (List.nodup_finRange K) pre,
    fun i ↦ ⟨continuous A v i,complete_box A v i⟩⟩

theorem family (K n : ℕ) :
    D1Resident.Certified (schedule K n) ∧
    ∀ A : Board K n,
      (∀ i : Fin K, (selections A i).card = n) ∧
      Accepted (Ledger.init (station K n)) (initial A) ∧
      (initial A).length = 2 + 18*n + 13*K + n*K ∧
      ∀ v : Fin n → Bool, Evaluation A v :=
  ⟨certified K n,fun A ↦ ⟨selection_count A,prepared_ok A,initial_length A,evaluation A⟩⟩

theorem replays_length (A : Board K n) (vs : List (Fin n → Bool)) :
    (initial A).length +
      (vs.map fun v ↦ (online K v ++ questions n (List.finRange K)).length).sum =
      upfront K n + vs.length * (2*n+K) := by
  rw [initial_length]
  congr 1
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_append,online_length,questions_length,
      List.length_finRange,List.length_cons,Nat.succ_mul vs.length,Nat.add_comm]

end BeeKEMVariants.Dynamic.D1ResidentMatrix
