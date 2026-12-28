module

public import Proofs.BeeKEMVariants.D1.History.ResidentLate

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable (d : Schedule p) (X : Input r w) (ys : List (Fin w)) (i : Fin r)

def request := Request.deliver (p.a i) (d.num i) p.root

def requests := receiving d X ys ++ [request d i]

def final := execute p (requests d X ys i)

theorem omitted (once : ys.Nodup) :
    number (w := w) i ∉ (state d X ys).hist.inbox p.root := by
  rw [box _ _ _ once]
  exact fresh_row d i _

theorem past (ok : Certified d) (once : ys.Nodup) :
    let g := (state d X ys).hist
    g.dag.past (number (w := w) i) ⊆ g.inbox p.root ↔ X i ⊆ ys.toFinset := by
  dsimp only
  rw [(record d X ys i).past,box _ _ _ once]
  constructor
  · intro all j hj
    have mem := all (Finset.mem_union_right _ (Finset.mem_map_of_mem d.old hj))
    exact (Finset.mem_map' d.old).mp ((Finset.mem_union.mp mem).resolve_left
      ((main_stock d).free j))
  exact fun yes ↦ Finset.union_subset_union (ok.all i) (Finset.map_subset_map.mpr yes)

theorem paid_iff (ok : Certified d) (once : ys.Nodup) :
    let g := (state d X ys).hist
    Policy.paid g.dag g.event (g.inbox p.root) p.root (number (w := w) i) = true ↔
      X i ⊆ ys.toFinset := by
  dsimp only
  rw [Policy.paid,decide_eq_true_eq]
  constructor
  · intro all j hj
    have mem : d.old j ∈ (state d X ys).hist.dag.past (number (w := w) i) := by
      rw [(record d X ys i).past]
      exact Finset.mem_union_right _ (Finset.mem_map_of_mem d.old hj)
    have active := (old_access d X ys ok once j).member
    exact List.mem_toFinset.mpr ((old_received d X ys once j).mp
      (all (d.old j) mem (Policy.active_iff.mpr active)))
  exact fun sub j mem _ ↦ (past d X ys i ok once).mpr sub mem

theorem admission (ok : Certified d) (once : ys.Nodup) :
    Ledger.delivery (state d X ys) (p.a i) (d.num i) p.root =
      some (number (w := w) i) ↔ X i ⊆ ys.toFinset := by
  have sent := record d X ys i
  have now := live d X ys once
  have mem := Finset.mem_singleton_self p.root
  exact (TransportReview.ordinary sent.index (Ledger.index_sound sent.index).1
    (omitted d X ys i once) sent.event (now.inside _ mem) (now.clean _ mem).empty).trans
    (past d X ys i ok once)

theorem ready_iff (ok : Certified d) (once : ys.Nodup) :
    Ready (state d X ys).hist (number (w := w) i) p.root ↔ X i ⊆ ys.toFinset := by
  rw [← admission d X ys i ok once,Ledger.delivery_iff]
  exact (and_iff_right (record d X ys i).index).symm

theorem decision (ok : Certified d) (once : ys.Nodup) :
    Ledger.plan (state d X ys) (request d i) =
      if X i ⊆ ys.toFinset then .receive p.root (number (w := w) i) else .deny := by
  have idx := (record d X ys i).index
  have gate := ready_iff d X ys i ok once
  by_cases h : X i ⊆ ys.toFinset
  · rw [ite_eq_left h]
    exact accept idx (gate.mpr h)
  rw [ite_eq_right h,request,Ledger.plan,Ledger.delivery,idx]
  have no := mt gate.mp h
  simp [Option.filter,Ready] at no ⊢
  simp [no]

theorem accepted (ok : Certified d) (once : ys.Nodup) :
    Accepted (Ledger.init p.root) (requests d X ys i) ↔ X i ⊆ ys.toFinset := by
  rw [requests,accepted_append,and_iff_right (received d X ys once),accepted_cons]
  change Ledger.plan (state d X ys) (request d i) ≠ .deny ∧ _ ↔ _
  rw [decision d X ys i ok once,and_iff_left (Accepted.nil _)]
  split
  · exact iff_of_true (by nofun) (by assumption)
  exact iff_of_false (fun h ↦ h rfl) (by assumption)

end BeeKEMVariants.Dynamic.D1Resident
