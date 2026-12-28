module

public import Proofs.BeeKEM.Security.PhaseCostPruneFairKI
public import Proofs.BeeKEM.Security.OracleRoundTripReliable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Average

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

open FixedCoins

variable {ι : Type*} {P : Nat → Suite} {σ : Nat → Type} {bits m q h N W : Nat → Nat}
    {J : Cuts q N} [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {hh : ∀ z, 0 < h z}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {T : Primitive P} {D : Schedules J}

def Honest (T : Primitive P) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (H : RandomBits.KeysClass P) : Prop :=
  RandomBits.HKR S (RandomBits.RoundTrip.includeTest T e H)

theorem Honest.core {H : RandomBits.KeysClass P} (hk : Honest T e S H) : RandomBits.HKR S H :=
  RandomBits.Secure.mono hk fun _ h ↦ Or.inr h

variable {U : Algorithms ι bits m q N}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N)
    (correct : Negligible (fun z ↦ RandomBits.RoundTrip.independentError (S z)))
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include correct v pb pm pq ph pn room tape law load independent

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (hk : Honest T e S (RandomBits.Original.sharedClass T (raw U D T S e h Z)))
    (se : RandomBits.CPA S (Atomic.length P bits)
      (RandomBits.Original.encryptionClass T (raw U D T S e h Z)))
    (out : RandomBits.Root S e (RandomBits.Original.publicClass T (raw U D T S e h Z)))
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Adequate U J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  have ki := FairBits.raw_ki (hh := hh) v pb pm pq ph pn room tape law load independent
    hk.core se out base actor ok
  have avg := RandomBits.RoundTrip.actual_small pb tape law hk correct
  have rel := RandomBits.RoundTrip.raw (hh := hh) (e := e) v pm pq ph
    (fun z ↦ RandomBits.RoundTrip.marginal (independent z)) avg (fun z ↦ (room z).le)
    (Actor.originals_limit q A)
  exact ⟨ki,rel,Growth.raw_score ⟨ki,rel⟩⟩

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (hk : Honest T e S (RandomBits.Tagged.sharedClass T (flex U D T S e h Z enc)))
    (se : RandomBits.CPA S (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass T (flex U D T S e h Z enc)))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Adequate U J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  have ki := FairBits.flex_ki (hh := hh) v pb pm pq ph pn room tape law load independent
    parse uniformKey hk.core se base actor ok
  have avg := RandomBits.RoundTrip.actual_small pb tape law hk correct
  have rel := RandomBits.RoundTrip.flex (hh := hh) (e := e) (enc := enc) (decode := decode) v pm pq ph
    (fun z ↦ RandomBits.RoundTrip.marginal (independent z)) avg (fun z ↦ (room z).le)
    (Actor.tagged_limit A)
  exact ⟨ki,rel,Growth.flex_score ⟨ki,rel⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Average
