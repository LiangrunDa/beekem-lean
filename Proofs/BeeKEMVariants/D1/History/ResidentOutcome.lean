module

public import Proofs.BeeKEMVariants.D1.History.ResidentDecision

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable (d : Schedule p) (X : Input r w) (ys : List (Fin w)) (i : Fin r)

theorem final_history (ok : Certified d) (once : ys.Nodup) :
    let g := (state d X ys).hist
    (final d X ys i).hist =
      if X i ⊆ ys.toFinset then g.receive p.root (number (w := w) i) else g := by
  rw [final,requests,execute,Ledger.run_append]
  change Ledger.nextHist (state d X ys) (Ledger.plan (state d X ys) (request d i)) = _
  rw [decision d X ys i ok once]
  split <;> rfl

theorem final_iff (ok : Certified d) (once : ys.Nodup) :
    number (w := w) i ∈ (final d X ys i).hist.inbox p.root ↔ X i ⊆ ys.toFinset := by
  rw [final_history d X ys i ok once]
  split
  · rename_i yes
    have full := (past d X ys i ok once).mpr yes
    have seen := (Ledger.index_sound (record d X ys i).index).1
    rw [receive_full seen full]
    exact iff_of_true (Finset.mem_insert_self ..) yes
  exact iff_of_false (omitted d X ys i once) (by assumption)

theorem final_resident (ok : Certified d) (once : ys.Nodup) :
    Resident (final d X ys i).hist p.root := by
  rw [final_history d X ys i ok once]
  split
  · exact (kept d X ys ok once).receive _ _
  exact kept d X ys ok once

theorem final_age (ok : Certified d) (once : ys.Nodup) :
    Authorized (final d X ys i).hist (number (w := w) i) p.root := by
  apply (access d X ys ok once i).later _ (final_resident d X ys i ok once)
  rw [final,requests,execute,Ledger.run_append]
  exact Ledger.run_extends _ _

theorem final_small (ok : Certified d) (once : ys.Nodup) :
    Small (final d X ys i).hist := by
  rw [final_history d X ys i ok once]
  split <;> exact small d X ys once

theorem prefix_small (ok : Certified d) (once : ys.Nodup) {qs : List (Request U)}
    (pre : qs.IsPrefix (requests d X ys i)) :
    Small (execute p qs).hist ∧ Clean (execute p qs).hist (execute p qs).hist.seen p.root := by
  obtain ⟨tail,eq⟩ := pre
  have le : (execute p qs).hist.Extends (final d X ys i).hist := by
    rw [final,← eq,execute,execute,Ledger.run_append]
    exact Ledger.run_extends _ _
  refine ⟨(final_small d X ys i ok once).earlier le,?_⟩
  intro j mem
  rw [← le.event j mem]
  exact (final_resident d X ys i ok once).never j (le.seen mem)

theorem count (ok : Certified d) (once : ys.Nodup) :
    (requests d X ys i).length = 3+6*w+13*r+mass X+ys.length ∧
    (final d X ys i).hist.seen.card = 1+4*w+7*r := by
  constructor
  · rw [requests,List.length_append,receiving,List.length_append,prep_length,fetch,
      List.length_map,List.length_singleton]
    omega
  have rank : (final d X ys i).hist.rank = 2+4*w+7*r := by
    have now : (state d X ys).hist.rank = 2+4*w+7*r := by
      rw [state_eq,(intake d X ys once).rank,prepared_rank]
    rw [final_history d X ys i ok once]
    split <;> exact now
  have eq : (final d X ys i).hist.rank = (final d X ys i).hist.seen.card+1 :=
    (Ledger.valid_run (Ledger.valid_init p.root) _).reachable.rank_eq
  omega

theorem final_old (ok : Certified d) (once : ys.Nodup) (j : Fin w) :
    Authorized (final d X ys i).hist (d.old j) p.root ∧
      (d.old j ∈ (final d X ys i).hist.inbox p.root ↔ j ∈ ys) := by
  constructor
  · apply (old_access d X ys ok once j).later _ (final_resident d X ys i ok once)
    rw [final,requests,execute,Ledger.run_append]
    exact Ledger.run_extends _ _
  rw [final_history d X ys i ok once]
  split
  · rename_i yes
    have full := (past d X ys i ok once).mpr yes
    have seen := (Ledger.index_sound (record d X ys i).index).1
    have ne : d.old j ≠ number (w := w) i := by
      have before := (execute p d.initial).hist.before ((main_stock d).known j)
      rw [d.count] at before
      unfold number
      omega
    rw [receive_full seen full,Finset.mem_insert,or_iff_right ne]
    exact old_received d X ys once j
  exact old_received d X ys once j

theorem receive_prefix {zs : List (Fin w)} (pre : zs.IsPrefix ys) :
    (receiving d X zs).IsPrefix (requests d X ys i) := by
  obtain ⟨rest,rfl⟩ := pre
  refine ⟨fetch d.addr p.root rest ++ [request d i],?_⟩
  simp [requests,receiving,fetch,List.append_assoc]

end BeeKEMVariants.Dynamic.D1Resident
