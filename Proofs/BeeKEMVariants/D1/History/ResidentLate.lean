module

public import Proofs.BeeKEMVariants.D1.History.ResidentPrepared

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable (d : Schedule p) (X : Input r w) (ys : List (Fin w))

def receiving := prep d X ++ fetch d.addr p.root ys

def state := execute p (receiving d X ys)

theorem state_eq :
    state d X ys = Ledger.run (formed d X) (fetch d.addr p.root ys) := by
  rw [state,receiving,execute,Ledger.run_append]
  rfl

theorem progress : Ledger.Progress (formed d X) (state d X ys) := by
  rw [state_eq]
  exact Ledger.run_progress _ _

theorem complete_progress : Ledger.Progress (execute p d.initial) (state d X ys) :=
  (prepared_later d X).trans (progress d X ys)

theorem intake (once : ys.Nodup) :
    Got (formed d X) (fetch d.addr p.root ys) p.root (common d) d.old ys.toFinset := by
  have le := prepared_later d X
  exact ordered_choices (d.indexed.later le) (d.prepared.main.toLiveSet.later le.hist)
    ((main_stock d).later le.hist) (by simp) (root_frozen d X) once

theorem received (once : ys.Nodup) : Accepted (Ledger.init p.root) (receiving d X ys) :=
  (prepared_ok d X).append (intake d X ys once).accepted

theorem box (once : ys.Nodup) :
    (state d X ys).hist.inbox p.root = common d ∪ ys.toFinset.map d.old := by
  rw [state_eq]
  exact (intake d X ys once).box

theorem live (once : ys.Nodup) :
    let g := (state d X ys).hist
    Scene g (g.inbox p.root) {p.root} := by
  dsimp only
  rw [box _ _ _ once]
  exact (d.prepared.main.toScene.select (main_stock d) ys.toFinset).later
    (complete_progress d X ys).hist

theorem kept (ok : Certified d) (once : ys.Nodup) : Resident (state d X ys).hist p.root := by
  apply (root_stable d X ok).quiet (progress d X ys).hist
  rw [state_eq,(intake d X ys once).same]

theorem small (once : ys.Nodup) : Small (state d X ys).hist := by
  rw [state_eq]
  exact (intake d X ys once).small (prepared_small d X)

theorem old_received (once : ys.Nodup) (j : Fin w) :
    d.old j ∈ (state d X ys).hist.inbox p.root ↔ j ∈ ys := by
  rw [box _ _ _ once,Finset.mem_union,or_iff_right ((main_stock d).free j),
    Finset.mem_map' d.old,List.mem_toFinset]

theorem send_next {j : Fin w} (once : ys.Nodup) (miss : j ∉ ys) :
    let t := state d X ys
    let q := Request.deliver (d.addr j).1 (d.addr j).2 p.root
    Ledger.plan t q = .receive p.root (d.old j) ∧
      t.hist.dag.past (d.old j) ⊆ t.hist.inbox p.root ∧
      state d X (ys ++ [j]) = Ledger.step t q := by
  have le := complete_progress d X ys
  have got := next_choice (d.indexed.later le) (d.prepared.main.toLiveSet.later le.hist)
    ((main_stock d).later le.hist) (by simp) (box _ _ _ once)
    (show j ∉ ys.toFinset by simpa using miss)
  refine ⟨got.1,got.2.1,?_⟩
  rw [state_eq,state_eq,fetch,List.map_append,Ledger.run_append]
  rfl

theorem old_access (ok : Certified d) (once : ys.Nodup) (j : Fin w) :
    Authorized (state d X ys).hist (d.old j) p.root :=
  (old_auth d X ok j).later (progress d X ys).hist (kept d X ys ok once)

theorem access (ok : Certified d) (once : ys.Nodup) (i : Fin r) :
    Authorized (state d X ys).hist (number (w := w) i) p.root :=
  (new_auth d X ok i).later (progress d X ys).hist (kept d X ys ok once)

theorem record (i : Fin r) :
    Posted (state d X ys) p d.old d.common d.num X i (number (w := w) i) :=
  (prepared_row d X i).2.later (progress d X ys)

end BeeKEMVariants.Dynamic.D1Resident
