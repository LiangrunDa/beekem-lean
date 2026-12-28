module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveAudit
public import Proofs.BeeKEM.Security.CommonAdaptiveCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open Cost (Tick)
open Compile (Program)
open Route.Meter (Picker ignoreTag rawPicker)

variable {P : Suite} {X σ : Type} {m q h k L M u p : Nat}
    {J : X → Design m q k L M} (V : ∀ i, Program (J i))

def empty (m q k L M : Nat) : Program (blank m q k L M) where
  build _ := ⟨⟨fun _ ↦ false,fun _ ↦ false⟩,3⟩
  test _ _ := ⟨false,1⟩
  build_value _ := rfl
  test_value _ _ := rfl

def extra : ∀ i, Program (extend J i)
  | none => empty m q k L M
  | some i =>
    { build := fun r ↦ ((V i).build r).map id
      test := fun r t ↦ ((V i).test r t).map id
      build_value := (V i).build_value
      test_value := (V i).test_value }

theorem extra_within (limit : ∀ i, (V i).Within p) :
    ∀ i, (extra V i).Within (p+3)
  | none => ⟨fun _ ↦ Nat.le_add_left 3 _,
      fun _ _ _ _ ↦ Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)⟩
  | some i => ⟨fun r ↦ Nat.add_le_add ((limit i).build r) (by decide : 1 ≤ 3),
      fun r t len views ↦ Nat.add_le_add ((limit i).test r t len views) (by decide : 1 ≤ 3)⟩

variable (d : Nat) (C : Controller P m q h Unit X σ)
    (B : Controller P m q h (Tags P q) X σ) (r : Fin L)

def raw : Picker (ignoreTag (Adaptive.original J (C.tree d ()) r)) :=
  rawPicker (fun _ pool side ↦ certify V C (simulated pool side) d ())
    (fun _ pool side ↦ certify_value V C (simulated pool side) d ())

def flex : Picker (exported J (B.tree d) r) where
  run j pool side pk :=
    let tags := Derived.Meter.register j side pk
    let result := certify V B (simulated pool side) d tags.value
    ⟨result.value,tags.steps + result.steps + 3⟩
  correct _ _ _ _ := by
    simp only [certify_value,Derived.Meter.register_value,exported,Adaptive.dispatch]

theorem raw_within (limit : ∀ i, (V i).Within p) (single : C.Within u) :
    (raw V d C r).Within (certifyCost h L d u p) :=
  fun _ pool side _ ↦ certify_steps V C _ d () (simulated_within pool side) single limit

def flexCost (q h L d u p : Nat) := (q+1)*6 + 2 + certifyCost h L d u p + 3

theorem flex_within (limit : ∀ i, (V i).Within p) (single : B.Within u) :
    (flex V d B r).Within (flexCost q h L d u p) :=
  fun j pool side pk ↦ Nat.add_le_add_right (Nat.add_le_add
    (Derived.Meter.register_steps j side pk)
    (certify_steps V B _ d _ (simulated_within pool side) single limit)) 3

theorem flex_poly {q h L d u p : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) (pd : PolyBound d) (pu : PolyBound u) (pp : PolyBound p) :
    PolyBound (fun z ↦ flexCost (q z) (h z) (L z) (d z) (u z) (p z)) :=
  let tags := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  (tags.add (certify_poly ph pl pd pu pp)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
