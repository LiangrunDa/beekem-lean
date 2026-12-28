module

public import Proofs.BeeKEM.Security.LotteryCostProgram
public import Proofs.BeeKEM.Security.LotteryOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open IdealSecret
open Meter.Actor (DerivedCode originals tagged RawPrice FlexPrice fixed fixed_fits)
open Select.Meter (runRaw_value runFlex_value work_poly)

variable {P : Nat → Suite} {bits m q h L M p u : Nat → Nat} {σ : Nat → Type}
    {J : Strategies m q L M}

abbrev Engine (J : Strategies m q L M) := ∀ z k, Program (J z k)

namespace Engine

variable (V : Engine J)

def Bounded (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k → (V z k).Within (p z)

abbrev cost (m q h p u : Nat → Nat) :=
  fun z ↦ Program.bound (m z) (q z) (h z) (p z) (u z)

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pu : PolyBound u) : PolyBound (cost m q h p u) :=
  (((work_poly pm pq ph (pp.add (PolyBound.const 1))).add
    (Meter.Actor.extra_poly pq pu)).add pp).add (PolyBound.const 4)

variable (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

def rawDevices : RawGroups.Devices (rawPlans J hh e fill (originals q A) pad) :=
  fun z k i r j b ↦ {
    run := fun pool w vs d ↦
      (V z k).replay i r (hh z) (plain (e z)) (fill z) (fixed (q z) (A z)) (pad z)
        j b pool w (Derived.tags w.1.1.1 j) vs d
    correct := fun pool w vs d ↦
      ((V z k).replay_value i r (hh z) (plain (e z)) (fill z) (fixed (q z) (A z)) (pad z)
        j b pool w (Derived.tags w.1.1.1 j) vs d).trans
        (runRaw_value _ _ _ _ _ _ _ _ _ _ _ _ pool w vs d) }

def flexDevices : FlexGroups.Devices (flexPlans J hh enc fill (tagged B) pad) :=
  fun z k i r j b ↦ {
    run := fun pool w aux vs d ↦
      (V z k).replay i r (hh z) (derived (enc z)) (fill z) (B z) (pad z)
        j b pool w aux vs (enc z ∘ d)
    correct := fun pool w aux vs d ↦
      ((V z k).replay_value i r (hh z) (derived (enc z)) (fill z) (B z) (pad z)
        j b pool w aux vs (enc z ∘ d)).trans
        (runFlex_value _ _ _ _ _ _ _ _ _ _ _ _ pool w aux vs d) }

theorem raw_bounded (bound : Bounded V p) (price : RawPrice q u A) :
    RawGroups.Bounded (rawDevices V hh e fill A pad) (cost m q h p u) :=
  fun z k pos i r j b pool w vs d ↦
    (V z k).replay_steps i r (hh z) (plain (e z)) (fill z) (fixed (q z) (A z)) (pad z)
      j b pool w (Derived.tags w.1.1.1 j) vs d (bound z k pos) (fixed_fits (price z))

theorem flex_bounded (bound : Bounded V p) (price : FlexPrice u B) :
    FlexGroups.Bounded (flexDevices V hh enc fill B pad) (cost m q h p u) :=
  fun z k pos i r j b pool w aux vs d ↦
    (V z k).replay_steps i r (hh z) (derived (enc z)) (fill z) (B z) (pad z)
      j b pool w aux vs (enc z ∘ d) (bound z k pos) (price z)

end Engine
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
