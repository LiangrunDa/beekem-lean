module

public import Proofs.BeeKEM.Security.CommonCostRouteCensus
public import Proofs.BeeKEM.Security.CommonCostSubclass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census.Meter

open IdealSecret
open Compile (OriginalTests DerivedTests)
open Route.Meter (RawReady FlexReady rawSeries flexSeries)
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (DerivedCode originals tagged)

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h L M : Nat → Nat}
    {J : Route.Meter.Designs X m q L M} {pick : Route.Meter.Originals P X m q h L}
    {tag : Route.Meter.Tagged P X m q h L} {rule : Residual.Rules m}
    (V : Route.Meter.Implement J) (R : Checks rule)
    (U : Route.Meter.Choose pick) (T : Route.Meter.ChooseTag tag)

def Ready (R : Checks rule) (q : Nat → Nat) := ∃ v, PolyBound v ∧ CheckTime R q v

inductive RawCert (Y : RawPolicy P bits m σ) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) where
  | score {D H} (active : Route.Meter.RawCert V U Y D H) : RawCert Y D H
  | probe (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
      (fill : ∀ z, (P z).SK) (A : Select.Meter.Actor.Original P bits m σ)
      (pad : ∀ z, Bits (bits z)) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
      RawCert Y (plainTests J rule pick hh e fill pad A) (rawDevices V R U hh e fill pad A)

inductive FlexCert (Y : FlexPolicy P bits m q σ) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) where
  | score {D H} (active : Route.Meter.FlexCert V T Y D H) : FlexCert Y D H
  | probe (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
      (fill : ∀ z, (P z).SK) (B : DerivedCode P bits m q σ)
      (pad : ∀ z, Bits (bits z)) (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y B) :
      FlexCert Y (taggedTests J rule tag hh enc fill pad B) (flexDevices V R T hh enc fill pad B)

variable {V R U T} (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include pm pq ph

theorem raw_permits (ready : RawReady V U) (ruleCost : Ready R q)
    (Y : RawPolicy P bits m σ) (A : Select.Meter.Actor.Original P bits m σ)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    let D := rawSeries J pick hh e fill pad (originals q A)
    let E := rawPlans J rule pick hh e fill pad (originals q A)
    let cert := RawCert V R U Y
    OriginalTests.Key cert Y.unit (Oracle.OneKey.programs (Direct.left D) (sizes m q h)) ∧
    OriginalTests.Cipher cert Y.unit (Oracle.Single.programs (Direct.right D) (sizes m q h)) ∧
    OriginalTests.Output cert Y.unit (Direct.terminal D) ∧
    OriginalTests.Key cert Y.unit (Oracle.OneKey.programs (Direct.left E) (sizes m q h)) ∧
    OriginalTests.Cipher cert Y.unit (Oracle.Single.programs (Direct.right E) (sizes m q h)) ∧
    OriginalTests.Output cert Y.unit (Direct.terminal E) := by
  obtain ⟨a,b,c⟩ := Route.Meter.raw_permits hh e fill pad pm pq ph ready Y A base actor
  have sub : ∀ D H, Route.Meter.RawCert V U Y D H → RawCert V R U Y D H :=
    fun _ _ x ↦ .score x
  refine ⟨OriginalTests.include_cert sub a,OriginalTests.include_cert sub b,
    OriginalTests.include_cert sub c,?_⟩
  obtain ⟨p,pp,pieces⟩ := ready.build
  obtain ⟨r,pr,route⟩ := ready.route
  obtain ⟨v,pv,check⟩ := ruleCost
  obtain ⟨u,pu,player⟩ := actor.2
  rw [← plain_eq hh e fill pad A]
  exact OriginalTests.permits (cert := RawCert V R U Y)
    (ready.short.mul (pq.add (PolyBound.const 1)).clog_two) ph (sizes_poly pm pq ph)
    (cost_poly pm pq ph pp pv pr pu) Y.poly (.probe hh e fill A pad base actor)
    (raw_bounded V R U hh e fill pad A pieces check route player)

theorem flex_permits (ready : FlexReady V T) (ruleCost : Ready R q)
    (Y : FlexPolicy P bits m q σ) (B : DerivedCode P bits m q σ)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y B) :
    let D := flexSeries J tag hh enc fill pad (tagged B)
    let E := flexPlans J rule tag hh enc fill pad (tagged B)
    let cert := FlexCert V R T Y
    DerivedTests.Key cert Y.unit (Oracle.OneKey.programs (Flex.left D) (fun z ↦ sizes m q h z+1)) ∧
    DerivedTests.Cipher cert Y.unit (Oracle.Single.programs (Flex.right D) (sizes m q h)) ∧
    DerivedTests.Key cert Y.unit (Oracle.OneKey.programs (Flex.left E) (fun z ↦ sizes m q h z+1)) ∧
    DerivedTests.Cipher cert Y.unit (Oracle.Single.programs (Flex.right E) (sizes m q h)) := by
  obtain ⟨a,b⟩ := Route.Meter.flex_permits hh enc fill pad pm pq ph ready Y B base actor
  have sub : ∀ D H, Route.Meter.FlexCert V T Y D H → FlexCert V R T Y D H :=
    fun _ _ x ↦ .score x
  refine ⟨DerivedTests.include_cert sub a,DerivedTests.include_cert sub b,?_⟩
  obtain ⟨p,pp,pieces⟩ := ready.build
  obtain ⟨r,pr,route⟩ := ready.route
  obtain ⟨v,pv,check⟩ := ruleCost
  obtain ⟨u,pu,player⟩ := actor.2
  rw [← tagged_eq hh enc fill pad B]
  exact DerivedTests.permits (cert := FlexCert V R T Y)
    (ready.short.mul (pq.add (PolyBound.const 1)).clog_two) ph (sizes_poly pm pq ph)
    (cost_poly pm pq ph pp pv pr pu) Y.poly (.probe hh enc fill B pad base actor)
    (flex_bounded V R T hh enc fill pad B pieces check route player)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census.Meter
