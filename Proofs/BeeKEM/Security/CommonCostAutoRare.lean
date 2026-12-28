module

public import Proofs.BeeKEM.Security.CommonCostAutoSingle
public import Proofs.BeeKEM.Security.CommonAutoBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (DerivedCode originals originals_limit tagged_limit)

variable {X σ : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable [∀ z, Countable (X z)]
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
variable {len : ∀ z, (P z).SK → Nat} {d : Nat → Nat}

include v pm pq ph pl fixed small room

section OriginalOutput

variable {W : RawPermit P bits m q L} {Y : RawPolicy P bits m σ}
    {A : Select.Meter.Actor.Original P bits m σ} {B : PlainKit P X bits m q L}

theorem raw_rare
    (rare : ExceptionsRare (lift (scheme B)) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z))
    (G : RawSingle hh W Y S len e) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A)
    (admit : W X B) (fast : Fast B) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  have done := Auto.raw_rare v pm pq ph pl fixed small room (scheme B)
    (originals_limit q A) rare (rawSingle G) (raw_runs pm pq ph pl G base actor admit fast)
  exact ⟨done.1,done.2,Growth.raw_score done⟩

theorem raw_bits (log : Cover.Logarithmic d)
    (seen : ∀ z, Public.ReadsBits (originals q A z) (d z))
    (rare : ScoreRare (lift (scheme B)) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z))
    (G : RawSingle hh W Y S len e) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A)
    (admit : W X B) (fast : Fast B) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Auto.raw_bits v pm pq ph pl fixed small room log (scheme B) (originals_limit q A)
    seen rare (rawSingle G) (raw_runs pm pq ph pl G base actor admit fast)

end OriginalOutput

section DerivedOutput

variable {W : FlexPermit P bits m q L} {Y : FlexPolicy P bits m q σ}
    {D : DerivedCode P bits m q σ} {C : TaggedKit P X bits m q L}

theorem flex_rare (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (rare : ExceptionsRare (scheme C) hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Select.Meter.Actor.tagged D))
    (G : FlexSingle hh W Y S len enc) (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y D)
    (admit : W X C) (fast : Fast C) :
    UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged D) enc decode) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged D) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Select.Meter.Actor.tagged D) enc decode) := by
  have done := Auto.flex_rare v pm pq ph pl fixed small room (scheme C) parse
    (tagged_limit D) rare (flexSingle G) (flex_runs pm pq ph pl G base actor admit fast)
  exact ⟨done.1,done.2,Growth.flex_score done⟩

theorem flex_bits (log : Cover.Logarithmic d) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (seen : ∀ z t, Public.ReadsBits (Select.Meter.Actor.tagged D z t) (d z))
    (rare : ScoreRare (scheme C) hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Select.Meter.Actor.tagged D))
    (G : FlexSingle hh W Y S len enc) (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y D)
    (admit : W X C) (fast : Fast C) :
    UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged D) enc decode) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged D) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Select.Meter.Actor.tagged D) enc decode) :=
  Auto.flex_bits v pm pq ph pl fixed small room log (scheme C) parse (tagged_limit D)
    seen rare (flexSingle G) (flex_runs pm pq ph pl G base actor admit fast)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
