module

public import Proofs.BeeKEM.Security.CommonCostMixLaw
public import Proofs.BeeKEM.Security.CommonSampleRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (Short RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged)
open Residual (magnitude)

variable {m q h L a bits w : Nat → Nat} {C : Catalog m q w} {use : Schedule m}
    {r : Residual.Rules m} {V : Builders C} {U : Readers use} {R : Checks r}

structure Prepared (V : Builders C) (U : Readers use) (R : Checks r) : Prop where
  short : Short w
  build : ∃ b, PolyBound b ∧ BuildTime V b
  access : ∃ p, PolyBound p ∧ ReadTime U p
  check : ∃ v, PolyBound v ∧ CheckTime R q v

theorem prepared_all (pw : Short w) (build : ∃ b, PolyBound b ∧ BuildTime V b) :
    Prepared V (unrestrictedReaders m) (unconditional m) :=
  ⟨pw,build,⟨_,PolyBound.const 1,read_all m⟩,⟨_,PolyBound.const 1,unconditional_cost m q⟩⟩

variable {P : Nat → Suite} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    (cost : Prepared V U R) (dual : Dual.Consistent K S) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z) (eligible : Sample.Eligible r)

include cost dual pm pq ph fixed small room eligible

section Raw

variable {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}
    (reads : ∀ z k, 1 ≤ k → Public.Reads (Sample.accesses (use z k)) (originals q A z))

include reads

theorem raw_one {pos : ∀ z, 0 < L z} (pl : PolyBound L)
    (tiny : UniformSmall (magnitude (Sample.charge C use r pos hh K e (fun _ ↦ Data.unchanged)
      S (fun z _ ↦ originals q A z))))
    (games : OriginalTests S len (RawPair pos V U R X h) X.unit e)
    (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  obtain ⟨_,pb,build⟩ := cost.build
  obtain ⟨_,pp,access⟩ := cost.access
  obtain ⟨_,pv,check⟩ := cost.check
  obtain ⟨⟨x,y,z⟩,⟨l,d,o⟩⟩ :=
    raw_permits pos V U R hh e fill pad pm pq ph cost.short pl pb pp pv build access check X A base actor
  exact Sample.raw_one dual pm pq ph pl fixed small (Meter.Actor.originals_limit q A)
    room eligible reads tiny games.independent games.lengths games.nike games.se games.output x y z l d o

theorem raw_rare {pos : ∀ z, 0 < a z} (pa : PolyBound a)
    (rare : Sample.Rare C use r hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ originals q A z) a)
    (games : OriginalTests S len (RawPair (Sample.long pos) V U R X h) X.unit e)
    (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) :=
  raw_one cost dual pm pq ph fixed small room eligible reads (Lottery.Retry.length_poly pa)
    (Sample.charge_small _ _ _ _ _ _ _ _ _ pos rare) games base actor

end Raw

section Flex

variable {X : FlexPolicy P bits m q σ} {B : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ z k, 1 ≤ k → ∀ t, Public.Reads (Sample.accesses (use z k)) (tagged B z t))

include parse reads

theorem flex_one {pos : ∀ z, 0 < L z} (pl : PolyBound L)
    (tiny : UniformSmall (magnitude (Sample.charge C use r pos hh K e
      (fun z ↦ Derived.transform (enc z) (decode z)) S (tagged B))))
    (games : DerivedTests S len (FlexPair pos V U R X h) X.unit enc)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode := by
  obtain ⟨_,pb,build⟩ := cost.build
  obtain ⟨_,pp,access⟩ := cost.access
  obtain ⟨_,pv,check⟩ := cost.check
  obtain ⟨⟨x,y⟩,⟨l,d⟩⟩ :=
    flex_permits pos V U R hh enc fill pad pm pq ph cost.short pl pb pp pv build access check X B base actor
  exact Sample.flex_one parse dual pm pq ph pl fixed small (Meter.Actor.tagged_limit B)
    room eligible reads games.uniformKey tiny games.independent games.lengths games.nike games.se x y l d

theorem flex_rare {pos : ∀ z, 0 < a z} (pa : PolyBound a)
    (rare : Sample.Rare C use r hh K e
      (fun z ↦ Derived.transform (enc z) (decode z)) S (tagged B) a)
    (games : DerivedTests S len (FlexPair (Sample.long pos) V U R X h) X.unit enc)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode :=
  flex_one cost dual pm pq ph fixed small room eligible parse reads (Lottery.Retry.length_poly pa)
    (Sample.charge_small _ _ _ _ _ _ _ _ _ pos rare) games base actor

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected
