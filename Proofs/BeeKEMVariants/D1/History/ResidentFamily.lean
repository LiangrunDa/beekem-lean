module

public import Proofs.BeeKEMVariants.D1.History.ResidentOutcome

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

structure AtStation (d : Schedule p) (X : Input r w) (ys : List (Fin w)) : Prop where
  accepted : Accepted (Ledger.init p.root) (receiving d X ys)
  allOld : ∀ j, Authorized (state d X ys).hist (d.old j) p.root
  oldBox : ∀ j, d.old j ∈ (state d X ys).hist.inbox p.root ↔ j ∈ ys
  allNew : ∀ i : Fin r, Authorized (state d X ys).hist (number (w := w) i) p.root
  newBox : ∀ i : Fin r, number (w := w) i ∉ (state d X ys).hist.inbox p.root
  root : Resident (state d X ys).hist p.root
  alone : Scene (state d X ys).hist ((state d X ys).hist.inbox p.root) {p.root}
  update : ∀ j ∉ ys,
    let t := state d X ys
    let q := Request.deliver (d.addr j).1 (d.addr j).2 p.root
    Ledger.plan t q = .receive p.root (d.old j) ∧
      t.hist.dag.past (d.old j) ⊆ t.hist.inbox p.root ∧ state d X (ys ++ [j]) = Ledger.step t q

structure Result (d : Schedule p) (X : Input r w) (ys : List (Fin w)) (i : Fin r) : Prop where
  sent : Posted (state d X ys) p d.old d.common d.num X i (number (w := w) i)
  paid :
    let g := (state d X ys).hist
    Policy.paid g.dag g.event (g.inbox p.root) p.root (number (w := w) i) = true ↔
      X i ⊆ ys.toFinset
  ready : Ready (state d X ys).hist (number (w := w) i) p.root ↔ X i ⊆ ys.toFinset
  deliver : Ledger.delivery (state d X ys) (p.a i) (d.num i) p.root =
    some (number (w := w) i) ↔ X i ⊆ ys.toFinset
  plan : Ledger.plan (state d X ys) (request d i) =
    if X i ⊆ ys.toFinset then .receive p.root (number (w := w) i) else .deny
  accept : Accepted (Ledger.init p.root) (requests d X ys i) ↔ X i ⊆ ys.toFinset
  finalAuth : Authorized (final d X ys i).hist (number (w := w) i) p.root
  finalBox : number (w := w) i ∈ (final d X ys i).hist.inbox p.root ↔ X i ⊆ ys.toFinset
  prefixes : ∀ qs, List.IsPrefix qs (requests d X ys i) →
    Small (execute p qs).hist ∧ Clean (execute p qs).hist (execute p qs).hist.seen p.root
  totals : (requests d X ys i).length = 3+6*w+13*r+mass X+ys.length ∧
    (final d X ys i).hist.seen.card = 1+4*w+7*r

theorem at_station (d : Schedule p) (ok : Certified d) (X : Input r w) (ys : List (Fin w))
    (once : ys.Nodup) : AtStation d X ys :=
  ⟨received d X ys once,old_access d X ys ok once,old_received d X ys once,
    access d X ys ok once,fun i ↦ omitted d X ys i once,
    kept d X ys ok once,live d X ys once,fun _ miss ↦ send_next d X ys once miss⟩

theorem result (d : Schedule p) (ok : Certified d) (X : Input r w) (ys : List (Fin w))
    (once : ys.Nodup) (i : Fin r) : Result d X ys i :=
  ⟨record d X ys i,paid_iff d X ys i ok once,ready_iff d X ys i ok once,
    admission d X ys i ok once,decision d X ys i ok once,accepted d X ys i ok once,
    final_age d X ys i ok once,final_iff d X ys i ok once,
    fun _ pre ↦ prefix_small d X ys i ok once pre,count d X ys i ok once⟩

theorem family (w r : ℕ) :
    ∃ d : Schedule (people w r), Certified d ∧
      ∀ X : Input r w, Accepted (Ledger.init (people w r).root) (prep d X) ∧
        (formed d X).hist.inbox (people w r).root = common d ∧
        ∀ ys : List (Fin w), ys.Nodup → AtStation d X ys ∧ ∀ i, Result d X ys i := by
  obtain ⟨d,ok⟩ := exists_schedule (people w r)
  exact ⟨d,ok,fun X ↦ ⟨prepared_ok d X,root_frozen d X,fun ys once ↦
    ⟨at_station d ok X ys once,result d ok X ys once⟩⟩⟩

end BeeKEMVariants.Dynamic.D1Resident
