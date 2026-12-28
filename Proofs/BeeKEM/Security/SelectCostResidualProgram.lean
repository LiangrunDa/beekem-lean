module

public import Proofs.BeeKEM.Security.SelectCostResidual
public import Proofs.BeeKEM.Security.OracleOneKeyCostFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open IdealSecret
open Residual (requiredRules)

variable {P : Nat → Suite} {bits m q h L unit : Nat → Nat}

variable (C : Menus m q L) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (B : Derived.Actors P bits m q)
    (pad : ∀ z, Bits (bits z))

def residualRawDevices : RawGroups.Devices
    (Residual.rawPlans (requiredPlans C) (requiredRules C) hh e fill A pad) :=
  fun z k i r j b ↦
    let v := rawDevices (residualPlans C) (residualClassifiers C) hh e fill A pad z k i r.succ j b
    { run := fun ps w vs us ↦ (v.run ps w vs us).map id
      correct := v.correct }

def residualFlexDevices : FlexGroups.Devices
    (Residual.flexPlans (requiredPlans C) (requiredRules C) hh enc fill B pad) :=
  fun z k i r j b ↦
    let v := flexDevices (residualPlans C) (residualClassifiers C) hh enc fill B pad z k i r.succ j b
    { run := fun ps w pk vs ds ↦ (v.run ps w pk vs ds).map id
      correct := v.correct }

def residualInstalled := FlexGroups.install (residualFlexDevices C hh enc fill B pad)

abbrev residualWork (m q h L : Nat → Nat) :=
  fun z ↦ work m q h (residualBound m q L) z + 1

theorem residualWork_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) : PolyBound (residualWork m q h L) :=
  (work_poly pm pq ph (residual_poly pm pq pl)).add (PolyBound.const 1)

variable {C hh e enc fill A B pad}

theorem residualRawBounded (limit : ∀ z, Game.QueryBound (A z) (q z+1)) :
    RawGroups.Bounded (residualRawDevices C hh e fill A pad) (residualWork m q h L) :=
  fun z k pos i r j b ps w vs us ↦ Nat.add_le_add_right
    (rawBounded (hh := hh) (e := e) (fill := fill) (pad := pad)
      (residual_bounded C) limit z k pos i r.succ j b ps w vs us) 1

theorem residualFlexBounded (limit : ∀ z t, Game.QueryBound (B z t) (q z+1)) :
    FlexGroups.Bounded (residualFlexDevices C hh enc fill B pad) (residualWork m q h L) :=
  fun z k pos i r j b ps w pk vs ds ↦ Nat.add_le_add_right
    (flexBounded (hh := hh) (enc := enc) (fill := fill) (pad := pad)
      (residual_bounded C) limit z k pos i r.succ j b ps w pk vs ds) 1

theorem residualRawTimed (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) (pu : PolyBound unit) (limit : ∀ z, Game.QueryBound (A z) (q z+1)) :
    let V := residualRawDevices C hh e fill A pad
    RawGroups.OneTimed V unit ∧ RawGroups.SingleTimed V unit ∧ RawGroups.TimedO V unit := by
  have pn := sizes_poly pm pq ph
  have pp := residualWork_poly pm pq ph pl
  have run := residualRawBounded (C := C) (hh := hh) (e := e) (fill := fill) (pad := pad) limit
  obtain ⟨a, b⟩ := RawGroups.one_timed ph pn pp pu run
  exact ⟨a, b, (RawGroups.timed ph pn pp pu run).2.2⟩

theorem residualFlexTimed (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) (pu : PolyBound unit) (limit : ∀ z t, Game.QueryBound (B z t) (q z+1)) :
    let V := residualFlexDevices C hh enc fill B pad
    FlexGroups.OneTimed V unit ∧ FlexGroups.SingleTimed V unit :=
  FlexGroups.one_timed ph (sizes_poly pm pq ph) (residualWork_poly pm pq ph pl) pu
    (residualFlexBounded limit)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
