module

public import Proofs.BeeKEM.Security.CommonPackFamily
public import Proofs.BeeKEM.Security.CommonPackCostOnline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Select.Meter (Actor)
open Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Engine)
open Lottery (Short RawPolicy FlexPolicy)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h L M B p r u : Nat → Nat}
    {J : Series m q L M} {R : Decoders P bits m q h L B}

abbrev Locators (R : Decoders P bits m q h L B) := ∀ z k, Locator (R z k)

def Bounded (C : Locators R) (r : Nat → Nat) :=
  ∀ z k, 1 ≤ k → (C z k).Within (r z)

def Fast (C : Locators R) := ∃ r, PolyBound r ∧ Bounded C r

def Ready (V : Engine J) := ∃ p, PolyBound p ∧ Engine.Bounded V p

variable (C : Locators R) (V : Engine J) (hh : ∀ z, 0 < h z)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (A : Actor.Original P bits m σ) (T : DerivedCode P bits m q σ)

def verified (R : Decoders P bits m q h L B) : Decoders P bits m q h L B :=
  fun z k ↦ Pack.checked (e z) (R z k)

def verify : Locators (verified e R) := fun z k ↦ (C z k).checked (e z)

theorem verify_fast (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (cheap : Fast C) : Fast (verify C e) := by
  obtain ⟨r,pr,ok⟩ := cheap
  exact ⟨_,Locator.price_poly pn pm pq ph pr,fun z k hk ↦
    (C z k).checked_within (e z) (ok z k hk)⟩

def rawDevices : Compile.Original.Devices (Pack.rawPlans J R hh fill pad e (originals q A)) :=
  fun z k ↦ rawBatch (C z k) (V z k) (hh z) (fill z) (pad z) (e z) (A z)

def flexDevices : Flex.Machine.Devices (Pack.flexPlans J R hh fill pad enc (Actor.tagged T)) :=
  fun z k ↦ flexBatch (C z k) (V z k) (hh z) (fill z) (pad z) (enc z) (T z)

def price (m q h p r u : Nat → Nat) : Nat → Nat :=
  fun z ↦ total (q z) (h z) (sizes m q h z) (p z) (r z) (u z)

theorem price_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (price m q h p r u) :=
  total_poly pq ph (sizes_poly pm pq ph) pp pr pu

theorem raw_bounded (cheap : Bounded C r) (limit : Engine.Bounded V p)
    (acting : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices C V hh fill pad e A) (price m q h p r u) :=
  fun z k hk ↦ rawBatch_limited _ _ _ _ _ _ _ (cheap z k hk) (limit z k hk) (acting z)

theorem flex_bounded (cheap : Bounded C r) (limit : Engine.Bounded V p)
    (acting : FlexPrice u T) :
    Flex.Machine.Bounded (flexDevices C V hh fill pad enc T) (price m q h p r u) :=
  fun z k hk ↦ flexBatch_limited _ _ _ _ _ _ _ (cheap z k hk) (limit z k hk) (acting z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
