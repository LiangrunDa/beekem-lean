module

public import Proofs.BeeKEM.Security.CommonCostVisibleFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter

open IdealSecret
open Route.Meter (Designs Implement Bounded)
open Compile (OriginalTests DerivedTests)
open Lottery (Short RawPolicy FlexPolicy)
open Select.Meter.Actor (DerivedCode originals)

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h L M : Nat → Nat}
    {J : Designs X m q L M} {pick : Originals P X m q h L} {tag : Variants P X m q h L}
    (V : Implement J) (U : Choose pick) (T : ChooseTag tag)

structure RawBudget : Prop where
  short : Short L
  build : ∃ p, PolyBound p ∧ Bounded V p
  route : ∃ r, PolyBound r ∧ RawTime U r

structure FlexBudget : Prop where
  short : Short L
  build : ∃ p, PolyBound p ∧ Bounded V p
  route : ∃ r, PolyBound r ∧ FlexTime T r

inductive RawCert (Y : RawPolicy P bits m σ) :
    Compile.Original.Certificate P (Wide.Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) where
  | run (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Select.Meter.Actor.Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
      RawCert Y (Visible.rawSeries J hh fill pad pick e (originals q A)) (rawDevices hh e fill pad V U A)

inductive FlexCert (Y : FlexPolicy P bits m q σ) :
    Flex.Machine.Certificate P (Wide.Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) where
  | run (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y B) :
      FlexCert Y (Visible.flexSeries J hh fill pad tag enc (Select.Meter.Actor.tagged B)) (flexDevices hh enc fill pad V T B)

variable {V U T} (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include pm pq ph

theorem raw_permits (ready : RawBudget V U) (Y : RawPolicy P bits m σ)
    (A : Select.Meter.Actor.Original P bits m σ) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) :
    let D := Visible.rawSeries J hh fill pad pick e (originals q A)
    let cert := RawCert V U Y
    OriginalTests.Key cert Y.unit (Oracle.OneKey.programs (Direct.left D) (sizes m q h)) ∧
    OriginalTests.Cipher cert Y.unit (Oracle.Single.programs (Direct.right D) (sizes m q h)) ∧
    OriginalTests.Output cert Y.unit (Direct.terminal D) := by
  obtain ⟨p, pp, pieces⟩ := ready.build
  obtain ⟨r, pr, route⟩ := ready.route
  obtain ⟨u, pu, player⟩ := actor.2
  exact OriginalTests.permits (cert := RawCert V U Y)
    (ready.short.mul (pq.add (PolyBound.const 1)).clog_two) ph (sizes_poly pm pq ph)
    (cost_poly pm pq ph pp pr pu) Y.poly (.run hh e fill A pad base actor)
    (raw_bounded hh e fill pad V U A pieces route player)

theorem flex_permits (ready : FlexBudget V T) (Y : FlexPolicy P bits m q σ)
    (B : DerivedCode P bits m q σ) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y B) :
    let D := Visible.flexSeries J hh fill pad tag enc (Select.Meter.Actor.tagged B)
    let cert := FlexCert V T Y
    DerivedTests.Key cert Y.unit (Oracle.OneKey.programs (Flex.left D) (fun z ↦ sizes m q h z+1)) ∧
    DerivedTests.Cipher cert Y.unit (Oracle.Single.programs (Flex.right D) (sizes m q h)) := by
  obtain ⟨p, pp, pieces⟩ := ready.build
  obtain ⟨r, pr, route⟩ := ready.route
  obtain ⟨u, pu, player⟩ := actor.2
  exact DerivedTests.permits (cert := FlexCert V T Y)
    (ready.short.mul (pq.add (PolyBound.const 1)).clog_two) ph (sizes_poly pm pq ph)
    (cost_poly pm pq ph pp pr pu) Y.poly (.run hh enc fill B pad base actor)
    (flex_bounded hh enc fill pad V T B pieces route player)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter
