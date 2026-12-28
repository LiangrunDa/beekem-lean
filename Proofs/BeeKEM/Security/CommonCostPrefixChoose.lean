module

public import Proofs.BeeKEM.Security.CommonCostPrefixMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter.Driver

open Cost (Tick)
open Compile (AccessCode Source)
open Adaptive.Meter (Reader audit audit_value audit_steps auditCost audit_poly)

variable {P : Suite} {m q h n L b p u : Nat} {X σ : Type}
    (D : Driver P n m X σ) {w : Inputs P m q h} (R : Reader w)
    (mark : User m → Bool) (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (k : Nat)

def policy (q : Nat) : Decision P m q h (Report X m q) :=
  (decideTree mark hh fill g k (D.opening (q+1))).remember

theorem report : (D.policy mark hh fill g k q).eval w =
    let y := (D.run R mark hh fill g k).value
    (y,y.2) := by
  rw [policy,Decision.remember_eval,run_value]

variable {C : X → Menu m q L} {use : Access m}
    (V : ∀ i, Source (C i)) (U : AccessCode use)

include R in
theorem caption (C : X → Menu m q L) (use : Access m) :
    let i := Decision.certified (plan C use k) (D.policy mark hh fill g k q) w
    extend (capped C use k) i = extend (plan C use k) i := by
  simp only [Decision.certified,D.report R]
  split
  · exact capped_eq C use k (D.run_length R mark hh fill g k)
  · rfl

def screen : Tick (Option (Report X m q)) :=
  let y := D.run R mark hh fill g k
  let pass := audit (program V U k) (y.value,y.value.2)
  ⟨if pass.value then some y.value else none,y.steps + pass.steps + 4⟩

theorem screen_value :
    (D.screen R mark hh fill g k V U).value =
      Decision.certified (plan C use k) (D.policy mark hh fill g k q) w := by
  simp only [screen,audit_value,Decision.certified,D.report R,Decision.check,
    capped_eq C use k (y := (D.run R mark hh fill g k).value) (D.run_length R mark hh fill g k)]

def screenCost (m q h L b p u : Nat) :=
  charge m q h u + auditCost L (logBound m q) (menuCost m q L b p) + 4

theorem screen_steps (cheap : R.Within) (bound : D.Within (q+1) u)
    (menus : ∀ i, (V i).Within b) (access : U.Within p) :
    (D.screen R mark hh fill g k V U).steps ≤ screenCost m q h L b p u :=
  Nat.add_le_add_right (Nat.add_le_add (D.run_steps R mark hh fill g k cheap bound)
    (audit_steps (program V U k) (result := ((D.run R mark hh fill g k).value,
      (D.run R mark hh fill g k).value.2)) (D.run_length R mark hh fill g k)
      (program_within V U k menus access))) 4

theorem screen_poly {m q h L b p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pb : PolyBound b) (pp : PolyBound p)
    (pu : PolyBound u) :
    PolyBound (fun z ↦ screenCost (m z) (q z) (h z) (L z) (b z) (p z) (u z)) :=
  ((charge_poly pm pq ph pu).add (audit_poly pl (log_poly pm pq)
    (menuCost_poly pm pq pl pb pp))).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter.Driver
