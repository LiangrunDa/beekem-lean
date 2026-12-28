module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticCases

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

namespace Broadcasts

open Wide.Select.Meter (Actor)
open Growing.RepeatedRecovery
open Pack.Syntax (BatchCase)
open Traffic.Bands.Mirror.Example
open Traffic.Bands.Mirror.Example.Meter (Setup Direct Announced rawCode flexCode)

open Traffic.Bands.Mirror.Example.Meter (States Fast FastTags raw_permits flex_permits)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)

variable {P : Nat → Suite} {bits m q h N W u unit : Nat → Nat}
    (A : Sampling.Setup P bits) (pu : PolyBound unit)

def rawPolicy (m q : Nat → Nat) : RawPolicy P bits m (States P bits m) where
  unit := unit
  poly := pu
  base e fill pad := e = A.e ∧ fill = A.fill ∧ pad = A.pad
  player G := ∃ a : Direct P bits m,
    (∀ z, Traffic.Bands.Mirror.Example.budget (a z).batch ≤ q z) ∧ rawCode a = G

def flexPolicy (m q : Nat → Nat) : FlexPolicy P bits m q (States P bits m) where
  unit := unit
  poly := pu
  base enc fill pad := enc = A.enc ∧ fill = A.fill ∧ pad = A.pad
  player G := ∃ a : Announced P bits m q, ∃ r, Known a r ∧
    (∀ z t, Traffic.Bands.Mirror.Example.budget (a z t).value.batch ≤ q z) ∧ flexCode a = G

theorem raw_allowed {r : Nat} (a : Direct P bits m) (cheap : PolyBound u)
    (cost : Fast a q r u) :
    RawClass (rawPolicy A pu m q) q (Actor.originals q (rawCode a)) :=
  ⟨_,raw_permits a cheap cost ⟨a,fun z ↦ (cost z).1,rfl⟩,rfl⟩

theorem flex_allowed {r d : Nat} (a : Announced P bits m q) (few : Known a r)
    (cheap : PolyBound u) (cost : FastTags a d u) :
    FlexClass (flexPolicy A pu m q) (Actor.tagged (flexCode a)) :=
  ⟨_,flex_permits a cheap cost ⟨a,r,few,fun z t ↦ (cost z t).2.1,rfl⟩,rfl⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {J : Cuts q N} {F : Fields bits m q N W}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem raw_bounded {X : Wide.Actors P bits m} (ok : RawClass (rawPolicy A pu m q) q X) :
    Bounded J hh K e S f (fun z _ ↦ X z) F := by
  obtain ⟨C,⟨⟨a,room,rfl⟩,_⟩,rfl⟩ := ok
  exact Shared.bounded (r := 0) (raw_shared a room)

theorem flex_bounded {X : Derived.Actors P bits m q} (ok : FlexClass (flexPolicy A pu m q) X) :
    Bounded J hh K e S f X F := by
  obtain ⟨C,⟨⟨a,r,few,room,rfl⟩,_⟩,rfl⟩ := ok
  exact Shared.bounded (flex_shared a few room)

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
