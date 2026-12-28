module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedStage

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable (d : Schedule p) (X : Input r w) (last : Fin r) (ys : List (Fin w))

def late := prep d X ++ fetch d.addr (p.b last) ys

def station := execute p (late d X last ys)

theorem station_eq :
    station d X last ys = Ledger.run (formed d X) (fetch d.addr (p.b last) ys) := by
  rw [station,late,execute,Ledger.run_append]
  rfl

theorem station_progress : Ledger.Progress (formed d X) (station d X last ys) := by
  rw [station_eq]
  exact Ledger.run_progress _ _

theorem total_progress : Ledger.Progress (execute p d.initial) (station d X last ys) :=
  (prepared_later d X).trans (station_progress d X last ys)

theorem old_steps (once : ys.Nodup) :
    Got (formed d X) (fetch d.addr (p.b last) ys) (p.b last) (d.common last) d.old ys.toFinset := by
  have le := prepared_later d X
  have wait := d.waiting last
  exact ordered_choices (d.indexed.later le) (wait.couple.roster.toLiveSet.later le.hist)
    (wait.stock.later le.hist) (by simp) (old_box d X last) once

theorem late_ok (once : ys.Nodup) : Accepted (Ledger.init p.root) (late d X last ys) :=
  (prepared_ok d X).append (old_steps d X last ys once).accepted

theorem late_box (once : ys.Nodup) :
    (station d X last ys).hist.inbox (p.b last) = d.common last ∪ ys.toFinset.map d.old := by
  rw [station_eq]
  exact (old_steps d X last ys once).box

theorem late_small (once : ys.Nodup) : Small (station d X last ys).hist := by
  rw [station_eq]
  exact (old_steps d X last ys once).small (prepared_small d X)

theorem late_rank (once : ys.Nodup) : (station d X last ys).hist.rank = 2+4*w+7*r := by
  rw [station_eq,(old_steps d X last ys once).rank,prepared_rank]

theorem late_scene (once : ys.Nodup) :
    let g := (station d X last ys).hist
    Scene g (g.inbox (p.b last)) (team p last) := by
  dsimp only
  rw [late_box _ _ _ _ once]
  have wait := d.waiting last
  exact (wait.couple.roster.select wait.stock ys.toFinset).later (total_progress d X last ys).hist

theorem late_row (i : Fin r) :
    Posted (station d X last ys) p d.old d.common d.num X i (number (w := w) i) :=
  (prepared_row d X i).2.later (station_progress d X last ys)

theorem next_step {j : Fin w} (once : ys.Nodup) (miss : j ∉ ys) :
    let t := station d X last ys
    let q := Request.deliver (d.addr j).1 (d.addr j).2 (p.b last)
    Ledger.plan t q = .receive (p.b last) (d.old j) ∧
      t.hist.dag.past (d.old j) ⊆ t.hist.inbox (p.b last) ∧
      station d X last (ys ++ [j]) = Ledger.step t q := by
  have le := total_progress d X last ys
  have wait := d.waiting last
  have got := next_choice (d.indexed.later le) (wait.couple.roster.toLiveSet.later le.hist)
    (wait.stock.later le.hist) (by simp) (late_box _ _ _ _ once)
    (show j ∉ ys.toFinset by simpa using miss)
  refine ⟨got.1,got.2.1,?_⟩
  rw [station_eq,station_eq,fetch,List.map_append,Ledger.run_append]
  rfl

end BeeKEMVariants.Dynamic.D1LocalShared
