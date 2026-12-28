module

public import Proofs.BeeKEM.Security.CommonCostAutoActor
public import Proofs.BeeKEM.Security.CommonCostPrefixChoose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open Cost (Tick)
open Prefix.Meter (Driver capped)
open Adaptive.Meter (Reader)
open Select.Meter.Actor (Code)
open Select.Meter.Log (fillBound fill_poly)

structure Kit (P : Suite) (n m q L : Nat) (X I : Type) where
  mark : I → User m → Tick Bool
  load : I → Tick (Watch P n m X)
  menu : X → Menu m q L
  source : ∀ i, Compile.Source (menu i)

namespace Kit

variable {P : Suite} {m n q h k L u v : Nat} {X I σ : Type} (B : Kit P n m q L X I)

structure Within (v : Nat) : Prop where
  mark : ∀ t a, (B.mark t a).steps ≤ v
  load : ∀ t, (B.load t).steps ≤ v
  watch : ∀ t, (B.load t).value.Within (q+1) v
  build : ∀ i, (B.source i).Within v

def initial (t : I) : User m → Bool := fun a ↦ (B.mark t a).value

def look (t : I) : Observer P n m X := (B.load t).value.observer

def design (k : Nat) := plan B.menu (all m) k

variable {w : Inputs P m q h} (R : Reader w) (hh : 0 < h) (fill : P.SK)
    (g : MapKey P n) (k : Nat) (t : I) (A : Tick (Code P m n σ))

def tree (a : Player P n m) : Decision P m q h (Report X m q) :=
  (decideTree (B.initial t) hh fill g k (opening (B.initial t) (B.look t) a)).remember

def run : Tick (Option (Report X m q)) :=
  let mask := Cost.Path.table (B.mark t)
  let watch := B.load t
  let driver := watch.value.driver mask.value A.value
  let out := driver.screen R mask.value hh fill g k B.source (Compile.unrestricted m)
  ⟨out.value,mask.steps+watch.steps+A.steps+out.steps+8⟩

theorem run_value :
    (B.run R hh fill g k t A).value =
      Decision.certified (B.design k) (B.tree hh fill g k t (A.value.player (q+1))) w := by
  simp only [run,Cost.Path.table_value,Driver.screen_value,Driver.policy,Watch.opening]
  rfl

include R in
theorem agreement :
    let i := Decision.certified (B.design k) (B.tree hh fill g k t (A.value.player (q+1))) w
    extend (capped B.menu (all m) k) i = extend (B.design k) i := by
  have eq := ((B.load t).value.driver (B.initial t) A.value).caption R (B.initial t)
    hh fill g k B.menu (all m)
  rw [Driver.policy,Watch.opening] at eq
  exact eq

def cost (m q h L u v : Nat) :=
  fillBound (m+1) v + v + u + Driver.screenCost m q h L v 1 (u+v+9) + 8

theorem run_steps (read : R.Within) (cheap : B.Within v)
    (select : A.steps ≤ u) (active : A.value.Within (q+1) u) :
    (B.run R hh fill g k t A).steps ≤ cost m q h L u v := by
  apply Nat.add_le_add_right _ 8
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Cost.Path.table_steps (cheap.mark t)) (cheap.load t)) select) ?_
  exact Driver.screen_steps _ R _ hh fill g k _ _ read
    (Watch.within _ _ _ active (cheap.watch t)) cheap.build
    Compile.AccessCode.unrestricted_within

theorem cost_poly {m q h L u v : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (fun z ↦ cost (m z) (q z) (h z) (L z) (u z) (v z)) :=
  let mask := fill_poly (pm.add (PolyBound.const 1)) pv
  let run := Driver.screen_poly pm pq ph pl pv (PolyBound.const 1)
    ((pu.add pv).add (PolyBound.const 9))
  (((mask.add pv).add pu).add run).add (PolyBound.const 8)

end Kit

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
