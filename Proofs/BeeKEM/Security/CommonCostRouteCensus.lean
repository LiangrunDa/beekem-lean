module

public import Proofs.BeeKEM.Security.CommonCostRoutePolicy
public import Proofs.BeeKEM.Security.CommonRouteCensusOne

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census.Meter

open IdealSecret
open Compile
open Route.Meter (Parts rawBatch flexBatch rawBatch_limited flexBatch_limited)
open Select.Meter.Actor (DerivedCode originals tagged RawPrice FlexPrice)

section Piece

variable {X : Type} {m q k L M p v : Nat} {J : X → Design m q k L M}
    {rule : Residual.Rule m} (V : ∀ i, Program (J i)) (R : Checker rule) (s : Fin L)

def inspect : Parts (observe J rule s) where
  build i := (V i).build s
  correct i := (V i).build_value s
  check i := (V i).auditor R s

theorem inspect_within (limit : ∀ i, (V i).Within p) (check : R.Within q v) :
    (inspect V R s).Within p (Program.finalCost p v) :=
  ⟨fun i ↦ (limit i).build s,fun i ↦ (V i).auditor_within R (limit i) check s⟩

end Piece

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h L M p r u v : Nat → Nat}
    {J : Route.Meter.Designs X m q L M} {pick : Route.Meter.Originals P X m q h L}
    {tag : Route.Meter.Tagged P X m q h L} {rule : Residual.Rules m}

abbrev Checks (rule : Residual.Rules m) := ∀ z k, Checker (rule z k)

def CheckTime (R : Checks rule) (q v : Nat → Nat) :=
  ∀ z k, 1 ≤ k → (R z k).Within (q z) (v z)

variable (V : Route.Meter.Implement J) (R : Checks rule)
    (U : Route.Meter.Choose pick) (T : Route.Meter.ChooseTag tag)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z))
    (A : Select.Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)

def plainTests (J : Route.Meter.Designs X m q L M) (rule : Residual.Rules m)
    (pick : Route.Meter.Originals P X m q h L) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (A : Select.Meter.Actor.Original P bits m σ) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine fun s ↦ Route.rawCells (observe (J z k) (rule z k) s)
    (pick z k s) (hh z) (e z) (fill z) k (originals q (Track.original q A) z) (pad z)

def taggedTests (J : Route.Meter.Designs X m q L M) (rule : Residual.Rules m)
    (tag : Route.Meter.Tagged P X m q h L) (hh : ∀ z, 0 < h z)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (B : DerivedCode P bits m q σ) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine fun s ↦ Route.flexCells (observe (J z k) (rule z k) s)
    (tag z k s) (hh z) (enc z) (fill z) k (tagged (Track.derived B) z) (pad z)

theorem plain_eq : plainTests J rule pick hh e fill pad A =
    rawPlans J rule pick hh e fill pad (originals q A) := by
  unfold plainTests
  rw [Track.original_eq]
  rfl

theorem tagged_eq : taggedTests J rule tag hh enc fill pad B =
    flexPlans J rule tag hh enc fill pad (tagged B) := by
  unfold taggedTests
  rw [Track.derived_eq]
  rfl

def rawDevices : Compile.Original.Devices (plainTests J rule pick hh e fill pad A) :=
  fun z k ↦ rawBatch (F := observe (J z k) (rule z k)) (inspect (V z k) (R z k))
    (U z k) (hh z) (e z) (fill z) k (Track.original q A z) (pad z)

def flexDevices : Flex.Machine.Devices (taggedTests J rule tag hh enc fill pad B) :=
  fun z k ↦ flexBatch (F := observe (J z k) (rule z k)) (inspect (V z k) (R z k))
    (T z k) (hh z) (enc z) (fill z) k (Track.derived B z) (pad z)

def cost (m q h p v r u : Nat → Nat) := fun z ↦
  Route.Meter.price (q z) (h z) (sizes m q h z) (p z) (Program.finalCost (p z) (v z))
    (r z) (u z+4) + 8

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pv : PolyBound v) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (cost m q h p v r u) :=
  let one := PolyBound.const 1
  let test := (((one.add pv).add one).add pp).add one
  (Route.Meter.price_poly pq ph (sizes_poly pm pq ph) pp test pr
    (pu.add (PolyBound.const 4))).add (PolyBound.const 8)

theorem raw_bounded (bound : Route.Meter.Bounded V p) (check : CheckTime R q v)
    (choose : Route.Meter.RawTime U r) (player : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices V R U hh e fill pad A) (cost m q h p v r u) :=
  fun z k hk ↦ rawBatch_limited (F := observe (J z k) (rule z k))
    (inspect (V z k) (R z k)) (U z k) (hh z) (e z) (fill z) k (Track.original q A z) (pad z)
    (fun s ↦ inspect_within _ _ s (bound z k hk) (check z k hk)) (choose z k hk)
    (Track.rawPrice player z)

theorem flex_bounded (bound : Route.Meter.Bounded V p) (check : CheckTime R q v)
    (choose : Route.Meter.FlexTime T r) (player : FlexPrice u B) :
    Flex.Machine.Bounded (flexDevices V R T hh enc fill pad B) (cost m q h p v r u) :=
  fun z k hk ↦ flexBatch_limited (F := observe (J z k) (rule z k))
    (inspect (V z k) (R z k)) (T z k) (hh z) (enc z) (fill z) k (Track.derived B z) (pad z)
    (fun s ↦ inspect_within _ _ s (bound z k hk) (check z k hk)) (choose z k hk)
    (Track.flexPrice player z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census.Meter
