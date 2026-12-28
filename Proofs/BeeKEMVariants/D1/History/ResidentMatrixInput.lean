module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixBits

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

abbrev Users (K n : ℕ) := Fin (1+3*n+2*K)

def roles (K n : ℕ) : Population (Users K n) (3*n) K := people (3*n) K

noncomputable def schedule (K n : ℕ) : Schedule (roles K n) :=
  Classical.choose (D1Resident.family (3*n) K)

theorem certified (K n : ℕ) : D1Resident.Certified (schedule K n) :=
  (Classical.choose_spec (D1Resident.family (3*n) K)).1

def station (K n : ℕ) : Users K n := (roles K n).root

def real (n : ℕ) (i : Fin K) := number (w := 3*n) i

noncomputable def initial (A : Board K n) := prep (schedule K n) (selections A)

noncomputable def online (K : ℕ) (v : Fin n → Bool) :=
  fetch (schedule K n).addr (station K n) (stream v)

noncomputable def query (n : ℕ) (i : Fin K) := D1Resident.request (schedule K n) i

noncomputable def readyState (A : Board K n) (v : Fin n → Bool) :=
  D1Resident.state (schedule K n) (selections A) (stream v)

noncomputable def transcript (A : Board K n) (v : Fin n → Bool) (i : Fin K) :=
  initial A ++ online K v ++ [query n i]

def upfront (K n : ℕ) := 2 + 18*n + 13*K + n*K

def oneLength (K n : ℕ) := 3 + 20*n + 13*K + n*K

def events (K n : ℕ) := 1 + 12*n + 7*K

variable (A : Board K n) (v : Fin n → Bool) (i : Fin K)

theorem initial_length : (initial A).length = upfront K n := by
  rw [initial,prep_length,total_count,upfront]
  omega

theorem online_length (K : ℕ) : (online K v).length = 2*n := by
  rw [online,fetch,List.length_map,stream_length]

theorem transcript_length : (transcript A v i).length = oneLength K n := by
  rw [transcript,List.length_append,List.length_append,initial_length,online_length,
    List.length_singleton,oneLength,upfront]
  omega

theorem run_online : readyState A v = Ledger.run (execute (roles K n) (initial A)) (online K v) :=
  D1Resident.state_eq _ _ _

theorem input_ok : D1Resident.AtStation (schedule K n) (selections A) (stream v) :=
  D1Resident.at_station _ (certified K n) _ _ (stream_nodup v)

theorem prepared_ok : Accepted (Ledger.init (station K n)) (initial A) :=
  D1LocalShared.prepared_ok _ _

theorem updates_ok : Accepted (execute (roles K n) (initial A)) (online K v) :=
  (accepted_append.mp (input_ok A v).accepted).2

theorem old_ready (j : Fin (3*n)) :
    D1Resident.Authorized (readyState A v).hist ((schedule K n).old j) (station K n) ∧
    ((schedule K n).old j ∈ (readyState A v).hist.inbox (station K n) ↔ j ∈ stream v) :=
  ⟨(input_ok A v).allOld j,(input_ok A v).oldBox j⟩

theorem new_ready :
    D1Resident.Authorized (readyState A v).hist (real n i) (station K n) ∧
      real n i ∉ (readyState A v).hist.inbox (station K n) :=
  ⟨(input_ok A v).allNew i,(input_ok A v).newBox i⟩

theorem trial :
    D1Resident.Result (schedule K n) (selections A) (stream v) i :=
  D1Resident.result _ (certified K n) _ _ (stream_nodup v) _

theorem row_iff :
    Ledger.delivery (readyState A v) ((roles K n).a i) ((schedule K n).num i) (station K n) =
      some (real n i) ↔ product A v i = false :=
  (trial A v i).deliver.trans (subset_iff A v i)

theorem paid_iff :
    let g := (readyState A v).hist
    Policy.paid g.dag g.event (g.inbox (station K n)) (station K n) (real n i) = true ↔
      product A v i = false := (trial A v i).paid.trans (subset_iff A v i)

theorem ready_iff : Ready (readyState A v).hist (real n i) (station K n) ↔
    product A v i = false := (trial A v i).ready.trans (subset_iff A v i)

theorem accepted_iff : Accepted (Ledger.init (station K n)) (transcript A v i) ↔
    product A v i = false := (trial A v i).accept.trans (subset_iff A v i)

theorem plan :
    Ledger.plan (readyState A v) (query n i) =
      if product A v i = false then .receive (station K n) (real n i) else .deny := by
  apply (trial A v i).plan.trans
  simp only [subset_iff,station,real]

theorem single_stats :
    let run := execute (roles K n) (transcript A v i)
    run.hist.seen.card = events K n ∧
      D1Resident.Authorized run.hist (real n i) (station K n) ∧
      (real n i ∈ run.hist.inbox (station K n) ↔ product A v i = false) ∧
      ∀ qs, List.IsPrefix qs (transcript A v i) → Small (execute (roles K n) qs).hist := by
  have t := trial A v i
  exact ⟨t.totals.2.trans (by unfold events; omega),t.finalAuth,
    t.finalBox.trans (subset_iff A v i),fun qs pre ↦ (t.prefixes qs pre).1⟩

end BeeKEMVariants.Dynamic.D1ResidentMatrix
