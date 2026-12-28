module

public import Proofs.BeeKEM.Security.CommonCostBitFamily
public import Proofs.BeeKEM.Security.CommonCostAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (BitReader DerivedCode originals RawPrice FlexPrice)

variable {X σ τ : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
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
variable {u p : Nat → Nat}

section OriginalOutput

variable {W : RawPermit P bits m q L} {Y : RawPolicy P bits m (BitReader.State σ)}
    {A : Select.Meter.Actor.Original P bits m σ} {B : PlainKit P X bits m q L}
    {V : BitReader.Readers bits m σ τ}

local notation "monitored" => originals q (BitReader.raw d V A)

theorem raw_reader (log : Cover.Logarithmic d) (pu : PolyBound u) (pp : PolyBound p)
    (cheap : BitReader.BasicCost V u) (active : RawPrice q p A)
    (rare : ScoreRare (lift (scheme B)) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ monitored z))
    (G : RawSingle hh W Y S len e) (base : Y.base e fill pad)
    (permit : Y.player (BitReader.raw d V A)) (admit : W X B) (fast : Fast B) :
    UniformSmall (advantage m q h hh K e S monitored) ∧ Reliable m q h hh K e S monitored ∧
      UniformSmall (Growth.rawExcess m q h hh K e S monitored) :=
  raw_bits v pm pq ph pl fixed small room log (BitReader.raw_reads d V A q) rare G base
    (BitReader.raw_allowed d V A log pu pp cheap active permit) admit fast

end OriginalOutput

section DerivedOutput

variable {W : FlexPermit P bits m q L} {Y : FlexPolicy P bits m q (BitReader.State σ)}
    {D : DerivedCode P bits m q σ} {C : TaggedKit P X bits m q L}
    {T : BitReader.TaggedReaders P bits m q σ τ}

local notation "monitored" => Select.Meter.Actor.tagged (BitReader.exported d T D)

theorem flex_reader (log : Cover.Logarithmic d) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (pu : PolyBound u) (pp : PolyBound p) (cheap : BitReader.TagCost T u) (active : FlexPrice p D)
    (rare : ScoreRare (scheme C) hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) monitored)
    (G : FlexSingle hh W Y S len enc) (base : Y.base enc fill pad)
    (permit : Y.player (BitReader.exported d T D)) (admit : W X C) (fast : Fast C) :
    UniformSmall (Derived.advantage m q h hh K e S monitored enc decode) ∧
      Derived.Reliable m q h hh K e S monitored enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S monitored enc decode) :=
  flex_bits v pm pq ph pl fixed small room log parse (BitReader.flex_reads d T D) rare G base
    (BitReader.flex_allowed d T D log pu pp cheap active permit) admit fast

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
