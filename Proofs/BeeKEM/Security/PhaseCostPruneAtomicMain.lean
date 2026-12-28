module

public import Proofs.BeeKEM.Security.PhaseCostPruneAtomic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.FixedCoins

open BatchFit.Meter (Codes Fast)
open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

open Oracle

variable {ι : Type*} {P : Nat → Suite} {σ : Nat → Type} {bits m q h N W : Nat → Nat}
    {J : Cuts q N} [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {hh : ∀ z, 0 < h z}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {T : Primitive P} {D : Schedules J}

variable {U : Algorithms ι bits m q N}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N)
    {ε : Nat → ℝ≥0∞} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn room tape law load independent

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (hk : Atomic.HKR S (Atomic.Original.sharedClass S (raw U D T S e h Z)))
    (se : Atomic.CPA S (Atomic.length P bits)
      (Atomic.Original.encryptionClass S (raw U D T S e h Z)))
    (out : Atomic.Root S e (Atomic.Original.publicClass S (raw U D T S e h Z)))
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Adequate U J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  apply Meter.raw_diagonal (len := Atomic.length P bits) v pb pm pq ph pn fixed small
    room tape law load base actor
  intro d
  obtain ⟨i,err,rare,good⟩ := ok d
  let a := U i d
  exact ⟨a.groups,a.width,a.plan,a.run,err,a.few,a.small,a.fast,rare,good,
    ⟨Atomic.Original.at_entry independent hk se out (i,d)⟩⟩

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (hk : Atomic.HKR S (Atomic.Tagged.sharedClass S (flex U D T S e h Z enc)))
    (se : Atomic.CPA S (Atomic.length P bits)
      (Atomic.Tagged.encryptionClass S (flex U D T S e h Z enc)))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Adequate U J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  apply Meter.flex_diagonal (len := Atomic.length P bits) v pb pm pq ph pn fixed small
    room tape law load parse base actor
  intro d
  obtain ⟨i,err,rare,good⟩ := ok d
  let a := U i d
  exact ⟨a.groups,a.width,a.plan,a.run,err,a.few,a.small,a.fast,rare,good,
    ⟨Atomic.Tagged.at_entry independent uniformKey hk se (i,d)⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.FixedCoins
