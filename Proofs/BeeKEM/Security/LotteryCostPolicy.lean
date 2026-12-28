module

public import Proofs.BeeKEM.Security.LotteryCostEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open IdealSecret
open Meter.Actor (DerivedCode originals tagged RawPrice FlexPrice)

structure Permission (P : Nat → Suite) (bits : Nat → Nat) (Codec Player : Type) where
  unit : Nat → Nat
  poly : PolyBound unit
  base : Codec → (∀ z, (P z).SK) → (∀ z, Bits (bits z)) → Prop
  player : Player → Prop

abbrev RawPolicy (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  Permission P bits (∀ z, (P z).SK ↪ Bits (bits z)) (Meter.Actor.Original P bits m σ)

abbrev FlexPolicy (P : Nat → Suite) (bits m q : Nat → Nat) (σ : Nat → Type) :=
  Permission P bits (∀ z, (P z).DK → Bits (bits z)) (DerivedCode P bits m q σ)

variable {P : Nat → Suite} {bits m q h L M p : Nat → Nat} {σ : Nat → Type}
    {J : Strategies m q L M} (V : Engine J) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

namespace RawPolicy

variable (X : RawPolicy P bits m σ)

def Allowed (X : RawPolicy P bits m σ) (q : Nat → Nat) (A : Meter.Actor.Original P bits m σ) :=
  X.player A ∧ ∃ u, PolyBound u ∧ RawPrice q u A

inductive Built (h : Nat → Nat) : RawGroups.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) (budget q) L where
  | make (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Meter.Actor.Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : X.base e fill pad) (actor : Allowed X q A) :
      Built h (rawPlans J hh e fill (originals q A) pad)
        (Engine.rawDevices V hh e fill A pad)

abbrev Key (h : Nat → Nat) := OriginalCost.Key (Built V X h) X.unit
abbrev Cipher (h : Nat → Nat) := OriginalCost.Cipher (Built V X h) X.unit
abbrev Output (h : Nat → Nat) := OriginalCost.Output (Built V X h) X.unit

theorem permits (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : Short L)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (base : X.base e fill pad) (actor : Allowed X q A) :
    let D := rawPlans J hh e fill (originals q A) pad
    Key V X h (Oracle.OneKey.programs (RawGroups.left D) (sizes m q h)) ∧
      Cipher V X h (Oracle.Single.programs (RawGroups.right D) (sizes m q h)) ∧
      Output V X h (RawGroups.terminal D) := by
  obtain ⟨u,pu,price⟩ := actor.2
  exact OriginalCost.permitted (pq.add (PolyBound.const 1)) pl ph (sizes_poly pm pq ph)
    (Engine.cost_poly pm pq ph pp pu) X.poly (.make hh e fill A pad base actor)
    (Engine.raw_bounded V hh e fill A pad cost price)

end RawPolicy

namespace FlexPolicy

variable (X : FlexPolicy P bits m q σ)

def Allowed (X : FlexPolicy P bits m q σ) (B : DerivedCode P bits m q σ) :=
  X.player B ∧ ∃ u, PolyBound u ∧ FlexPrice u B

inductive Built (h : Nat → Nat) : DerivedCost.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) (budget q) L where
  | make (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : X.base enc fill pad) (actor : Allowed X B) :
      Built h (flexPlans J hh enc fill (tagged B) pad)
        (Engine.flexDevices V hh enc fill B pad)

abbrev Key (h : Nat → Nat) := DerivedCost.Key (Built V X h) X.unit
abbrev Cipher (h : Nat → Nat) := DerivedCost.Cipher (Built V X h) X.unit

theorem permits (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : Short L)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (base : X.base enc fill pad) (actor : Allowed X B) :
    let D := flexPlans J hh enc fill (tagged B) pad
    Key V X h (Oracle.OneKey.programs (FlexGroups.left D) (fun z ↦ sizes m q h z + 1)) ∧
      Cipher V X h (Oracle.Single.programs (FlexGroups.right D) (sizes m q h)) := by
  obtain ⟨u,pu,price⟩ := actor.2
  exact DerivedCost.permitted (pq.add (PolyBound.const 1)) pl ph (sizes_poly pm pq ph)
    (Engine.cost_poly pm pq ph pp pu) X.poly (.make hh enc fill B pad base actor)
    (Engine.flex_bounded V hh enc fill B pad cost price)

end FlexPolicy

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
