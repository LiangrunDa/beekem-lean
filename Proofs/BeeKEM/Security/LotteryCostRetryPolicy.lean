module

public import Proofs.BeeKEM.Security.LotteryCostRetryProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open IdealSecret
open Meter.Actor (DerivedCode originals tagged)

variable {P : Nat → Suite} {bits m q h L t p : Nat → Nat} {σ : Nat → Type}
    {J : Strategies m q t L} (V : Engine J) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

namespace OriginalTests

variable (X : RawPolicy P bits m σ)

inductive Built (h : Nat → Nat) : RawGroups.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) (budget q) (scaleSize t L) where
  | make (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Meter.Actor.Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
      Built h (rawPlans J hh e fill (originals q A) pad)
        (Engine.rawDevices V hh e fill A pad)

abbrev Key (h : Nat → Nat) := OriginalCost.Key (Built V X h) X.unit
abbrev Cipher (h : Nat → Nat) := OriginalCost.Cipher (Built V X h) X.unit
abbrev Output (h : Nat → Nat) := OriginalCost.Output (Built V X h) X.unit

theorem permits (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pt : Short t)
    (pl : PolyBound L)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
    let D := rawPlans J hh e fill (originals q A) pad
    Key V X h (Oracle.OneKey.programs (RawGroups.left D) (sizes m q h)) ∧
      Cipher V X h (Oracle.Single.programs (RawGroups.right D) (sizes m q h)) ∧
      Output V X h (RawGroups.terminal D) := by
  obtain ⟨u,pu,price⟩ := actor.2
  exact OriginalCost.permitted (pq.add (PolyBound.const 1))
    (Short.mul pt pl.clog_two) ph (sizes_poly pm pq ph)
    (Engine.cost_poly pm pq ph pl pp pu) X.poly (.make hh e fill A pad base actor)
    (Engine.raw_bounded V hh e fill A pad cost price)

end OriginalTests

namespace DerivedTests

variable (X : FlexPolicy P bits m q σ)

inductive Built (h : Nat → Nat) : DerivedCost.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) (budget q) (scaleSize t L) where
  | make (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
      Built h (flexPlans J hh enc fill (tagged B) pad)
        (Engine.flexDevices V hh enc fill B pad)

abbrev Key (h : Nat → Nat) := DerivedCost.Key (Built V X h) X.unit
abbrev Cipher (h : Nat → Nat) := DerivedCost.Cipher (Built V X h) X.unit

theorem permits (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pt : Short t)
    (pl : PolyBound L)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
    let D := flexPlans J hh enc fill (tagged B) pad
    Key V X h (Oracle.OneKey.programs (FlexGroups.left D) (fun z ↦ sizes m q h z + 1)) ∧
      Cipher V X h (Oracle.Single.programs (FlexGroups.right D) (sizes m q h)) := by
  obtain ⟨u,pu,price⟩ := actor.2
  exact DerivedCost.permitted (pq.add (PolyBound.const 1))
    (Short.mul pt pl.clog_two) ph (sizes_poly pm pq ph)
    (Engine.cost_poly pm pq ph pl pp pu) X.poly (.make hh enc fill B pad base actor)
    (Engine.flex_bounded V hh enc fill B pad cost price)

end DerivedTests

section Catalogs

variable {w a : Nat → Nat} {C : Meter.Menus m q w}

abbrev Catalogs (C : Meter.Menus m q w) := ∀ z k, Catalog (C z k)

def Costed (U : Catalogs C) (p : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → (U z k).Within (p z)

def menus (U : Catalogs C) (pos : ∀ z, 0 < a z) : Engine (drawsFor C pos) :=
  fun z k ↦ (U z k).program (Nat.mul_pos (pos z) (Nat.succ_pos z))

def price (q a p : Nat → Nat) (z : Nat) := Catalog.price (q z) (length a z) (p z)

theorem bounded {U : Catalogs C} (pos : ∀ z, 0 < a z) (cost : Costed U p) :
    Engine.Bounded (menus U pos) (price q a p) :=
  fun z k hk ↦ (U z k).program_within _ (cost z k hk)

theorem price_poly (pq : PolyBound q) (pa : PolyBound a) (pp : PolyBound p) :
    PolyBound (price q a p) :=
  Catalog.price_poly pq (length_poly pa) pp

theorem short_pow (pw : Short w) (pl : PolyBound L) :
    Short (fun z ↦ w z ^ L z) := by
  apply Cost.poly_of_le (PolyBound.mul pw pl)
  intro z
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem short_space (pw : Short w) (pa : PolyBound a) :
    Short (space w a) :=
  short_pow pw (length_poly pa)

theorem short_address (pw : Short w) (pa : PolyBound a) :
    Short (scaleSize (space w a) (length a)) :=
  Short.mul (short_space pw pa) (length_poly pa).clog_two

end Catalogs
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
