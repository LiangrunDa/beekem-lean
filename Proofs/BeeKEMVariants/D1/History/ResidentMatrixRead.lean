module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixRun
public import Proofs.BeeKEMVariants.D1.History.ResidentRead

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

noncomputable def run := D1LocalSize.replay tr (station K n) (complete A v)

variable (normal : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z tape)
    (positive : 0 < tr.k)

include normal honest positive in
theorem individual (i : Fin K) (room : oneLength K n ≤ Q) :
    D1Resident.Exact params (D1LocalSize.replay tr (station K n) (transcript A v i))
      (oneLength K n) (station K n) (real n i) (product A v i = false) := by
  have length := transcript_length A v i
  rw [← length]
  have final := single_stats A v i
  exact D1Resident.read_execution params tr (pop := roles K n) normal honest positive
    (List.prefix_refl _) (length.trans_le room) final.2.1 final.2.2.1

variable (room : scanLength K n ≤ Q)
include normal honest positive room

theorem read_through (zs : List (Fin (3*n))) (pre : zs.IsPrefix (stream v)) (j : Fin (3*n)) :
    let pos := D1Resident.receiving (schedule K n) (selections A) zs
    D1Resident.Exact params (run tr A v) pos.length (station K n)
      ((schedule K n).old j) (j ∈ zs) := by
  have once := (stream_nodup v).sublist pre.sublist
  have portion : (D1Resident.receiving (schedule K n) (selections A) zs).IsPrefix (complete A v) := by
    obtain ⟨tail,eq⟩ := pre
    refine ⟨fetch (schedule K n).addr (station K n) tail ++ questions n (List.finRange K),?_⟩
    rw [complete,trace,online,← eq]
    simp only [fetch,D1Resident.receiving,initial,station,List.map_append,List.append_assoc]
  exact D1Resident.read_execution params tr (pop := roles K n) normal honest positive
    portion ((complete_length A v).trans_le room)
    (D1Resident.old_access _ _ _ (certified K n) once j)
    (D1Resident.old_received _ _ _ once j)

theorem read_old {order : List (Fin K)} (pre : order.IsPrefix (List.finRange K)) (j : Fin (3*n)) :
    D1Resident.Exact params (run tr A v) (trace A v order).length (station K n)
      ((schedule K n).old j) (j ∈ stream v) := by
  have s := snapshot A v order ((List.nodup_finRange K).sublist pre.sublist)
  apply D1Resident.read_execution params tr (pop := roles K n) normal honest positive
    (trace_prefix A v order pre) ((complete_length A v).trans_le room)
  · rw [execute_trace]
    exact s.old_auth j
  rw [execute_trace]
  exact s.old j

theorem read_query {order : List (Fin K)} (pre : order.IsPrefix (List.finRange K)) (i : Fin K) :
    D1Resident.Exact params (run tr A v) (trace A v order).length (station K n)
      (real n i) (i ∈ order ∧ product A v i = false) := by
  have s := snapshot A v order ((List.nodup_finRange K).sublist pre.sublist)
  apply D1Resident.read_execution params tr (pop := roles K n) normal honest positive
    (trace_prefix A v order pre) ((complete_length A v).trans_le room)
  · rw [execute_trace]
    exact s.row_auth i
  rw [execute_trace]
  exact s.asked i

theorem read_all (i : Fin K) :
    D1Resident.Exact params (run tr A v) (scanLength K n) (station K n) (real n i)
      (product A v i = false) := by
  have read := read_query params tr A v normal honest positive room (List.prefix_refl _) i
  rw [← complete_length A v]
  exact ⟨read.1.trans (and_iff_right (List.mem_finRange i)),read.2⟩

end BeeKEMVariants.Dynamic.D1ResidentMatrix
