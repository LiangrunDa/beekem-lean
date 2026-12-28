module

public import Proofs.BeeKEM.Security.CommonCostMixProbe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected

open IdealSecret
open Meter.Actor (DerivedCode originals tagged)
open Lottery (Short RawPolicy FlexPolicy)

variable {P : Nat → Suite} {bits m q h w L b p v : Nat → Nat} {σ : Nat → Type}
    {C : Catalog m q w} {use : Schedule m} {r : Residual.Rules m}
    (pos : ∀ z, 0 < L z) (V : Builders C) (U : Readers use) (R : Checks r)

inductive RawPair (X : RawPolicy P bits m σ) (h : Nat → Nat) :
    Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (count w L q) where
  | regular (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Meter.Actor.Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
      RawPair X h (rawPlans C use pos hh e fill pad (originals q A)) (rawDevices pos hh e fill pad V U A)
  | extra (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Meter.Actor.Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
      RawPair X h (rawProbes C use r pos hh e fill pad (originals q A)) (rawAuxDevices pos hh e fill pad V U R A)

inductive FlexPair (X : FlexPolicy P bits m q σ) (h : Nat → Nat) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (count w L q) where
  | regular (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
      FlexPair X h (flexPlans C use pos hh enc fill pad (tagged B)) (flexDevices pos hh enc fill pad V U B)
  | extra (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
      FlexPair X h (flexProbes C use r pos hh enc fill pad (tagged B)) (flexAuxDevices pos hh enc fill pad V U R B)

variable (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pw : Short w) (pl : PolyBound L)
    (pb : PolyBound b) (pp : PolyBound p) (pv : PolyBound v)
    (build : BuildTime V b) (access : ReadTime U p) (check : CheckTime R q v)

include pm pq ph pw pl pb pp pv build access check

theorem raw_permits (X : RawPolicy P bits m σ) (A : Meter.Actor.Original P bits m σ)
    (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
    let cert := RawPair pos V U R X h
    let D := rawPlans C use pos hh e fill pad (originals q A)
    let T := rawProbes C use r pos hh e fill pad (originals q A)
    let permit := fun Y : RawTasks P bits m q h w L ↦
      OriginalTests.Key cert X.unit (Oracle.OneKey.programs (Direct.left Y) (sizes m q h)) ∧
      OriginalTests.Cipher cert X.unit (Oracle.Single.programs (Direct.right Y) (sizes m q h)) ∧
      OriginalTests.Output cert X.unit (Direct.terminal Y)
    permit D ∧ permit T := by
  obtain ⟨u,pu,price⟩ := actor.2
  have addr := count_short pw pl pq
  constructor
  · exact OriginalTests.permits (cert := RawPair pos V U R X h) addr ph (sizes_poly pm pq ph)
      (charge_poly pm pq ph pw pl pb pp pu) X.poly (.regular hh e fill A pad base actor)
      (raw_bounded pos hh e fill pad V U A build access price)
  · exact OriginalTests.permits (cert := RawPair pos V U R X h) addr ph (sizes_poly pm pq ph)
      (extra_poly pm pq ph pw pl pb pp pv pu) X.poly (.extra hh e fill A pad base actor)
      (rawAux_bounded pos hh e fill pad V U R A build access check price)

theorem flex_permits (X : FlexPolicy P bits m q σ) (B : DerivedCode P bits m q σ)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
    let cert := FlexPair pos V U R X h
    let D := flexPlans C use pos hh enc fill pad (tagged B)
    let T := flexProbes C use r pos hh enc fill pad (tagged B)
    let permit := fun Y : FlexTasks P bits m q h w L ↦
      DerivedTests.Key cert X.unit (Oracle.OneKey.programs (Flex.left Y) (fun z ↦ sizes m q h z+1)) ∧
      DerivedTests.Cipher cert X.unit (Oracle.Single.programs (Flex.right Y) (sizes m q h))
    permit D ∧ permit T := by
  obtain ⟨u,pu,price⟩ := actor.2
  have addr := count_short pw pl pq
  constructor
  · exact DerivedTests.permits (cert := FlexPair pos V U R X h) addr ph (sizes_poly pm pq ph)
      (charge_poly pm pq ph pw pl pb pp pu) X.poly (.regular hh enc fill B pad base actor)
      (flex_bounded pos hh enc fill pad V U B build access price)
  · exact DerivedTests.permits (cert := FlexPair pos V U R X h) addr ph (sizes_poly pm pq ph)
      (extra_poly pm pq ph pw pl pb pp pv pu) X.poly (.extra hh enc fill B pad base actor)
      (flexAux_bounded pos hh enc fill pad V U R B build access check price)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected
