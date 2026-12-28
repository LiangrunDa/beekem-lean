module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixScan

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

variable (A : Board K n) (v : Fin n → Bool) (order : List (Fin K))

noncomputable def coordinate (K : ℕ) (j : Fin n) (b : Bool) :=
  fetch (schedule K n).addr (station K n) [mark j 0,mark j (extra b)]

theorem two_writes (K : ℕ) (j : Fin n) (b : Bool) : (coordinate K j b).length = 2 := rfl

theorem online_eq : online K v = (List.finRange n).flatMap (fun j ↦ coordinate K j (v j)) := by
  simp [online,stream,pairsOf,fetch,coordinate,List.map_flatMap]

noncomputable def trace (A : Board K n) (v : Fin n → Bool) (order : List (Fin K)) :=
  initial A ++ online K v ++ questions n order

noncomputable def complete (A : Board K n) (v : Fin n → Bool) :=
  trace A v (List.finRange K)

def scanLength (K n : ℕ) := upfront K n + 2*n + K

theorem execute_trace : execute (roles K n) (trace A v order) = current A v order := by
  rw [trace,execute,Ledger.run_append,Ledger.run_append,current,run_online]

theorem questions_length (n : ℕ) : (questions n order).length = order.length := List.length_map _

theorem trace_length : (trace A v order).length = upfront K n + 2*n + order.length := by
  rw [trace,List.length_append,List.length_append,initial_length,online_length,questions_length]

theorem complete_length : (complete A v).length = scanLength K n := by
  rw [complete,trace_length,List.length_finRange,scanLength]

theorem trace_append (more : List (Fin K)) :
    trace A v (order ++ more) = trace A v order ++ questions n more := by
  simp [trace,questions]

theorem trace_prefix {more : List (Fin K)} (pre : order.IsPrefix more) :
    (trace A v order).IsPrefix (trace A v more) := by
  obtain ⟨rest,rfl⟩ := pre
  exact ⟨_,(trace_append A v order rest).symm⟩

theorem trace_small (once : order.Nodup) {qs : List (Request (Users K n))}
    (pre : qs.IsPrefix (trace A v order)) :
    Small (execute (roles K n) qs).hist ∧
      Clean (execute (roles K n) qs).hist (execute (roles K n) qs).hist.seen (station K n) := by
  have s := snapshot A v order once
  obtain ⟨tail,eq⟩ := pre
  have ext : (execute (roles K n) qs).hist.Extends (current A v order).hist := by
    rw [← execute_trace,← eq,execute,execute,Ledger.run_append]
    exact Ledger.run_extends _ _
  refine ⟨s.small.earlier ext,?_⟩
  intro j mem
  rw [← ext.event j mem]
  exact s.stable.never _ (ext.seen mem)

theorem trace_count (once : order.Nodup) :
    (execute (roles K n) (trace A v order)).hist.seen.card = events K n := by
  rw [execute_trace,(snapshot A v order once).seen]
  have size : (readyState A v).hist.rank = 2+4*(3*n)+7*K := by
    rw [readyState,D1Resident.state_eq,
      (D1Resident.intake _ _ _ (stream_nodup v)).rank,prepared_rank]
  have eq : (readyState A v).hist.rank = (readyState A v).hist.seen.card+1 :=
    (Ledger.valid_run (Ledger.valid_init _) _).reachable.rank_eq
  unfold events
  omega

theorem trial_order (i : Fin K) :
    complete A v = trace A v ((List.finRange K).take i.val) ++ query n i ::
      questions n ((List.finRange K).drop (i.val+1)) := by
  rw [complete]
  conv_lhs => rw [Schedule.split i]
  rw [trace_append]
  rfl

def selectAnswer {V : Type} : Ledger.Decision V → Bool
  | .deny => true
  | _ => false

noncomputable def answers (A : Board K n) (v : Fin n → Bool) (i : Fin K) :=
  selectAnswer (Ledger.plan
    (execute (roles K n) (trace A v ((List.finRange K).take i.val))) (query n i))

theorem continuous (i : Fin K) :
    Ledger.plan (execute (roles K n) (trace A v ((List.finRange K).take i.val))) (query n i) =
      if product A v i = false then .receive (station K n) (real n i) else .deny := by
  rw [execute_trace]
  apply (snapshot A v _ (List.nodup_finRange K).take).decision
  have uniq := List.nodup_finRange K
  rw [Schedule.split i] at uniq
  exact fun hit ↦ (List.nodup_append.mp uniq).2.2 _ hit _ (List.mem_cons_self ..) rfl

theorem answers_eq : answers A v = product A v := by
  funext i
  rw [answers,continuous]
  cases product A v i <;> rfl

theorem complete_box (i : Fin K) :
    real n i ∈ (execute (roles K n) (complete A v)).hist.inbox (station K n) ↔
      product A v i = false := by
  rw [complete,execute_trace]
  exact ((snapshot A v _ (List.nodup_finRange K)).asked i).trans
    (and_iff_right (List.mem_finRange i))

end BeeKEMVariants.Dynamic.D1ResidentMatrix
