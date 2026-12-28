module

public import Proofs.BeeKEM.Security.CommonRouteHeader
public import Proofs.BeeKEM.Security.CommonCostRouteTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open Cost (Tick)
open Cost.Path (table_steps table_value)

variable {P : Suite} {X : Type} {m q h p r : Nat}

def gather (mark : User m → Bool) (ps : Index m q h → P.PK)
    (x : Draw P m q h) : Tick (Initial P m) :=
  Cost.Path.table fun a ↦ ⟨load mark ps x a,10⟩

theorem gather_value (mark : User m → Bool) (ps : Index m q h → P.PK) (x : Draw P m q h) :
    (gather mark ps x).value = load mark ps x := table_value _

theorem gather_price (mark : User m → Bool) (ps : Index m q h → P.PK) (x : Draw P m q h) :
    (gather mark ps x).steps ≤ (m+1)*13+2 := table_steps (p := 10) fun _ ↦ le_rfl

section Initial

variable (mark : User m → Bool) {sel : Initial P m → X} (run : Initial P m → Tick X)
    (ok : ∀ x, (run x).value = sel x)

def byInitial : Picker (ignoreTag (q := q) (h := h) (fromInitial mark sel)) :=
  rawPicker (fun _ ps x ↦
    let keys := gather mark ps x
    let out := run keys.value
    ⟨out.value,keys.steps+out.steps+3⟩)
    (fun _ _ _ ↦ by simp only [ok,gather_value,fromInitial])

def byInitialFlex : Picker (q := q) (h := h) (fromInitialFlex mark sel) :=
  byInitial mark run ok

def firstPrice (m r : Nat) := (m+1)*13+2+r+3

theorem byInitial_price (price : ∀ x, (run x).steps ≤ r) :
    (byInitial (q := q) (h := h) mark run ok).Within (firstPrice m r) :=
  fun _ ps x _ ↦ Nat.add_le_add_right (Nat.add_le_add (gather_price mark ps x) (price _)) 3

theorem byInitialFlex_price (price : ∀ x, (run x).steps ≤ r) :
    (byInitialFlex (q := q) (h := h) mark run ok).Within (firstPrice m r) :=
  byInitial_price mark run ok price

theorem first_poly {m r : Nat → Nat} (pm : PolyBound m) (pr : PolyBound r) :
    PolyBound (fun z ↦ firstPrice (m z) (r z)) :=
  let gather := ((pm.add (PolyBound.const 1)).mul (PolyBound.const 13)).add (PolyBound.const 2)
  (gather.add pr).add (PolyBound.const 3)

end Initial

section Header

variable {mark : Tags P q → User m → Bool} {sel : Tags P q → Initial P m → X}
    (flags : Tags P q → Tick (User m → Bool)) (run : Tags P q → Initial P m → Tick X)
    (first : ∀ y, (flags y).value = mark y) (ok : ∀ y x, (run y x).value = sel y x)

def byHeader : Picker (h := h) (fromHeader mark sel) where
  run j ps x y :=
    let ids := Derived.Meter.register j x y
    let mask := flags ids.value
    let keys := gather mask.value ps x
    let out := run ids.value keys.value
    ⟨out.value,ids.steps+mask.steps+keys.steps+out.steps+7⟩
  correct _ _ _ _ := by
    simp only [ok,first,gather_value,Derived.Meter.register_value,fromHeader]

def headerPrice (q m p r : Nat) := (q+1)*6+2+p+((m+1)*13+2)+r+7

theorem byHeader_price (choose : ∀ y, (flags y).steps ≤ p) (price : ∀ y x, (run y x).steps ≤ r) :
    (byHeader (h := h) flags run first ok).Within (headerPrice q m p r) :=
  fun j ps x y ↦ Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Derived.Meter.register_steps j x y) (choose _))
    (gather_price _ ps x)) (price _ _)) 7

theorem header_poly {q m p r : Nat → Nat} (pq : PolyBound q) (pm : PolyBound m)
    (pp : PolyBound p) (pr : PolyBound r) :
    PolyBound (fun z ↦ headerPrice (q z) (m z) (p z) (r z)) :=
  let register := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  let gather := ((pm.add (PolyBound.const 1)).mul (PolyBound.const 13)).add (PolyBound.const 2)
  (((register.add pp).add gather).add pr).add (PolyBound.const 7)

end Header

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
