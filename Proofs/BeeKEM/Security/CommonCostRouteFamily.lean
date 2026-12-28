module

public import Proofs.BeeKEM.Security.CommonCostRouteCell
public import Proofs.BeeKEM.Security.CommonCostTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open IdealSecret
open Compile (Program)
open AllowedTargets (combine)
open Select.Meter.Actor (DerivedCode originals tagged RawPrice FlexPrice)

abbrev Designs (X : Nat → Type) (m q L M : Nat → Nat) :=
  ∀ z k, X z → Design (m z) (q z) k (L z) (M z)

abbrev Originals (P : Nat → Suite) (X : Nat → Type) (m q h L : Nat → Nat) :=
  ∀ z : Nat, Nat → Fin (L z) → RawPick (P z) (m z) (q z) (h z) (X z)

abbrev Tagged (P : Nat → Suite) (X : Nat → Type) (m q h L : Nat → Nat) :=
  ∀ z : Nat, Nat → Fin (L z) → FlexPick (P z) (m z) (q z) (h z) (X z)

variable {P : Nat → Suite} {X σ : Nat → Type} {m q h bits L M p r u : Nat → Nat}
    (J : Designs X m q L M) (pick : Originals P X m q h L) (tag : Tagged P X m q h L)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z))

def rawSeries (A : Actors P bits m) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  fun z k ↦ combine fun s ↦ Route.rawCells (fun i ↦ cell (J z k i) s) (pick z k s)
    (hh z) (e z) (fill z) k (A z) (pad z)

def flexSeries (B : Derived.Actors P bits m q) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  fun z k ↦ combine fun s ↦ Route.flexCells (fun i ↦ cell (J z k i) s) (tag z k s)
    (hh z) (enc z) (fill z) k (B z) (pad z)

abbrev Implement := ∀ z k i, Program (J z k i)
abbrev Choose := ∀ z k s, Picker (ignoreTag (pick z k s))
abbrev ChooseTag := ∀ z k s, Picker (tag z k s)

variable {J pick tag} (V : Implement J) (U : Choose pick) (T : ChooseTag tag)
    (A : Select.Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)

def rawDevices : Compile.Original.Devices (rawSeries J pick hh e fill pad (originals q A)) :=
  fun z k ↦ rawBatch (F := fun s i ↦ cell (J z k i) s)
    (piece (V z k)) (U z k) (hh z) (e z) (fill z) k (A z) (pad z)

def flexDevices : Flex.Machine.Devices (flexSeries J tag hh enc fill pad (tagged B)) :=
  fun z k ↦ flexBatch (F := fun s i ↦ cell (J z k i) s)
    (piece (V z k)) (T z k) (hh z) (enc z) (fill z) k (B z) (pad z)

def Bounded (p : Nat → Nat) := ∀ z k, 1 ≤ k → ∀ i, (V z k i).Within (p z)

def RawTime (r : Nat → Nat) := ∀ z k, 1 ≤ k → ∀ s, (U z k s).Within (r z)

def FlexTime (r : Nat → Nat) := ∀ z k, 1 ≤ k → ∀ s, (T z k s).Within (r z)

def cost (m q h p r u : Nat → Nat) := fun z ↦
  price (q z) (h z) (sizes m q h z) (p z) (Program.last (q z) (p z)) (r z) (u z) + 8

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound u) : PolyBound (cost m q h p r u) :=
  let n := pq.add (PolyBound.const 1)
  let check := (((Cost.check_poly n n).add (PolyBound.const 2)).add pp).add (PolyBound.const 1)
  (price_poly pq ph (sizes_poly pm pq ph) pp check pr pu).add (PolyBound.const 8)

theorem raw_bounded (bound : Bounded V p) (choose : RawTime U r) (player : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices hh e fill pad V U A) (cost m q h p r u) :=
  fun z k hk ↦ rawBatch_limited (F := fun s i ↦ cell (J z k i) s)
    (piece (V z k)) (U z k) (hh z) (e z) (fill z) k (A z) (pad z)
    (fun s ↦ piece_within (V z k) s (bound z k hk)) (choose z k hk) (player z)

theorem flex_bounded (bound : Bounded V p) (choose : FlexTime T r) (player : FlexPrice u B) :
    Flex.Machine.Bounded (flexDevices hh enc fill pad V T B) (cost m q h p r u) :=
  fun z k hk ↦ flexBatch_limited (F := fun s i ↦ cell (J z k i) s)
    (piece (V z k)) (T z k) (hh z) (enc z) (fill z) k (B z) (pad z)
    (fun s ↦ piece_within (V z k) s (bound z k hk)) (choose z k hk) (player z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
