module

public import Proofs.BeeKEM.Security.CommonCostAutoRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter.Kit

open IdealSecret
open Cost (Tick)
open Prefix.Meter (capped)
open Route.Meter (Picker ignoreTag rawPicker)
open Adaptive.Meter (simulated simulated_within)
open Select.Meter.Actor (Code)

variable {P : Suite} {m n q h L u v : Nat} {X σ : Type}
    (B : Kit P n m q L X Unit) (C : Kit P n m q L X (Tags P q))
    (hh : 0 < h) (fill : P.SK) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (k : Nat) (A : Code P m n σ) (D : Select.Meter.Actor.Tagged P m n q σ)
    (r : Fin L)

def plainPick := Adaptive.original (B.design k) (B.tree hh fill (plain e) k ()
  (A.player (q+1))) r

def tagPick := Adaptive.exported (C.design k)
  (fun t ↦ C.tree hh fill (derived enc) k t (Select.Meter.Actor.select D t)) r

def rawCode : Picker (ignoreTag (B.plainPick hh fill e k A r)) :=
  rawPicker (fun _ ps x ↦ B.run (simulated ps x) hh fill (plain e) k () ⟨A,0⟩)
    (fun _ ps x ↦ B.run_value (simulated ps x) hh fill (plain e) k () ⟨A,0⟩)

def flexCode : Picker (C.tagPick hh fill enc k D r) where
  run j ps x aux :=
    let labels := Derived.Meter.register j x aux
    let result := C.run (simulated ps x) hh fill (derived enc) k labels.value (D labels.value)
    ⟨result.value,labels.steps+result.steps+3⟩
  correct _ _ _ _ := by
    simp only [run_value,Derived.Meter.register_value,tagPick,Adaptive.exported,
      Adaptive.dispatch,Select.Meter.Actor.select]

theorem raw_eq (j : Slot q) (ps : Index m q h → P.PK) (x : Draw P m q h) :
    let i := B.plainPick hh fill e k A r j ps x
    extend (capped B.menu (all m) k) i = extend (B.design k) i :=
  B.agreement (simulated ps x) hh fill (plain e) k () ⟨A,0⟩

theorem flex_eq (j : Slot q) (ps : Index m q h → P.PK) (x : Draw P m q h) (a : P.PK) :
    let i := C.tagPick hh fill enc k D r j ps x a
    extend (capped C.menu (all m) k) i = extend (C.design k) i :=
  C.agreement (simulated ps x) hh fill (derived enc) k
    (Function.update (Derived.tags x) j a) (D (Function.update (Derived.tags x) j a))

theorem raw_within (cheap : B.Within v) (active : A.Within (q+1) u) :
    (B.rawCode hh fill e k A r).Within (cost m q h L u v) :=
  fun _ ps x _ ↦ B.run_steps (simulated ps x) hh fill (plain e) k () ⟨A,0⟩
    (simulated_within ps x) cheap (Nat.zero_le _) active

def taggedCost (m q h L u v : Nat) := (q+1)*6+2+cost m q h L u v+3

theorem flex_within (cheap : C.Within v) (active : Select.Meter.Actor.Fits D u) :
    (C.flexCode hh fill enc k D r).Within (taggedCost m q h L u v) := by
  intro j ps x aux
  let t := (Derived.Meter.register j x aux).value
  exact Nat.add_le_add_right (Nat.add_le_add (Derived.Meter.register_steps j x aux)
    (C.run_steps (simulated ps x) hh fill (derived enc) k t (D t)
      (simulated_within ps x) cheap (active t).1 (active t).2)) 3

theorem tagged_poly {m q h L u v : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (fun z ↦ taggedCost (m z) (q z) (h z) (L z) (u z) (v z)) :=
  let tags := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  (tags.add (cost_poly pm pq ph pl pu pv)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter.Kit
