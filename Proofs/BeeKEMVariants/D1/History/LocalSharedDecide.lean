module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedLate

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

open TransportReview

variable (d : Schedule p) (X : Input r w) (last : Fin r) (ys : List (Fin w)) (i : Fin r)

def test := Request.deliver (p.a i) (d.num i) (p.b last)

def script := late d X last ys ++ [test d last i]

theorem absent (once : ys.Nodup) :
    number (w := w) i ∉ (station d X last ys).hist.inbox (p.b last) := by
  rw [late_box _ _ _ _ once]
  exact not_included d i last _

theorem common_past (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    let t := station d X last ys
    t.hist.dag.past (number (w := w) i) ⊆ t.hist.inbox (p.b last) ↔ X i ⊆ ys.toFinset := by
  dsimp only
  rw [(late_row d X last ys i).past,late_box _ _ _ _ once]
  constructor
  · intro all j hj
    have mem := all (Finset.mem_union_right _ (Finset.mem_map_of_mem d.old hj))
    exact (Finset.mem_map' d.old).mp ((Finset.mem_union.mp mem).resolve_left
      ((d.waiting last).stock.free j))
  exact fun yes ↦ Finset.union_subset_union sub (Finset.map_subset_map.mpr yes)

theorem paid (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    let g := (station d X last ys).hist
    Policy.paid g.dag g.event (g.inbox (p.b last)) (p.b last) (number (w := w) i) = true := by
  have wait := d.waiting last
  have cold := wait.second.later wait.stock (total_progress d X last ys).hist
  dsimp only
  rw [Policy.paid,decide_eq_true_eq,(late_row d X last ys i).past,late_box _ _ _ _ once]
  intro j mem live
  rcases Finset.mem_union.mp mem with shared | own
  · exact Finset.mem_union_left _ (sub shared)
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp own
  exact (cold k (Policy.active_iff.mp live)).elim

theorem delivery (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    Ledger.delivery (station d X last ys) (p.a i) (d.num i) (p.b last) =
      some (number (w := w) i) ↔ X i ⊆ ys.toFinset := by
  have row := late_row d X last ys i
  have scene := late_scene d X last ys once
  have mem : p.b last ∈ team p last := by simp [team]
  exact (ordinary row.index (Ledger.index_sound row.index).1 (absent d X last ys i once)
    row.event (scene.inside _ mem) (scene.clean _ mem).empty).trans
      (common_past d X last ys i once sub)

theorem ready (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    Ready (station d X last ys).hist (number (w := w) i) (p.b last) ↔ X i ⊆ ys.toFinset := by
  rw [← delivery d X last ys i once sub,Ledger.delivery_iff]
  exact (and_iff_right (late_row d X last ys i).index).symm

theorem decide_request (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    Ledger.plan (station d X last ys) (test d last i) =
      if X i ⊆ ys.toFinset then .receive (p.b last) (number (w := w) i) else .deny := by
  have idx := (late_row d X last ys i).index
  have ok := ready d X last ys i once sub
  by_cases h : X i ⊆ ys.toFinset
  · rw [ite_eq_left h]
    exact accept idx (ok.mpr h)
  rw [ite_eq_right h,test,Ledger.plan,Ledger.delivery,idx]
  have no := mt ok.mp h
  simp [Option.filter,Ready] at no ⊢
  simp [no]

theorem accept_iff (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    Accepted (Ledger.init p.root) (script d X last ys i) ↔ X i ⊆ ys.toFinset := by
  rw [script,accepted_append,and_iff_right (late_ok d X last ys once),accepted_cons]
  change Ledger.plan (station d X last ys) (test d last i) ≠ .deny ∧ _ ↔ _
  rw [decide_request d X last ys i once sub,and_iff_left (Accepted.nil _)]
  split
  · exact iff_of_true (by nofun) (by assumption)
  exact iff_of_false (fun h ↦ h rfl) (by assumption)

theorem script_history (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    let g := (station d X last ys).hist
    (execute p (script d X last ys i)).hist =
      if X i ⊆ ys.toFinset then g.receive (p.b last) (number (w := w) i) else g := by
  rw [script,execute,Ledger.run_append]
  change Ledger.nextHist (station d X last ys)
    (Ledger.plan (station d X last ys) (test d last i)) = _
  rw [decide_request d X last ys i once sub]
  split <;> rfl

theorem script_box (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    (execute p (script d X last ys i)).hist.inbox (p.b last) =
      let K := d.common last ∪ ys.toFinset.map d.old
      if X i ⊆ ys.toFinset then insert (number (w := w) i) K else K := by
  rw [script_history d X last ys i once sub]
  dsimp only
  split
  · rename_i yes
    have contained := (common_past d X last ys i once sub).mpr yes
    have seen := (Ledger.index_sound (late_row d X last ys i).index).1
    rw [receive_full seen contained,late_box _ _ _ _ once]
  exact late_box _ _ _ _ once

theorem script_small (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    Small (execute p (script d X last ys i)).hist := by
  rw [script_history d X last ys i once sub]
  split <;> exact late_small d X last ys once

theorem all_prefixes (once : ys.Nodup) (sub : d.common i ⊆ d.common last)
    {qs : List (Request U)} (pre : qs.IsPrefix (script d X last ys i)) :
    Small (execute p qs).hist := by
  obtain ⟨tail,eq⟩ := pre
  have all := script_small d X last ys i once sub
  rw [← eq,execute,Ledger.run_append] at all
  exact all.earlier (Ledger.run_extends _ tail)

theorem post_count (once : ys.Nodup) (sub : d.common i ⊆ d.common last) :
    (execute p (script d X last ys i)).hist.seen.card = 1+4*w+7*r := by
  have eq := (Ledger.valid_run (Ledger.valid_init p.root)
    (script d X last ys i)).reachable.rank_eq
  change (execute p (script d X last ys i)).hist.rank =
    (execute p (script d X last ys i)).hist.seen.card + 1 at eq
  have rank : (execute p (script d X last ys i)).hist.rank = 2+4*w+7*r := by
    rw [script_history d X last ys i once sub]
    split <;> exact late_rank d X last ys once
  omega

end BeeKEMVariants.Dynamic.D1LocalShared
