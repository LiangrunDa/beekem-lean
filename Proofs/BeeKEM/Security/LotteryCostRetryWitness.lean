module

public import Proofs.BeeKEM.Security.LotteryCostRetryGenerator

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L d w : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

open Residual

variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

open Meter.Actor (originals tagged originals_limit tagged_limit DerivedCode)

variable {σ : Nat → Type} {p : Nat → Nat} {S : ∀ z, Sources (P z) Unit}
    {len : ∀ z, (P z).SK → Nat}

variable {G : Generators m q L w} {U : Entries G} {F : Sharing.Tables m q L}

section Raw

variable {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw_witness (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : PolyBound w) (pl : PolyBound L) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Within U p)
    (ok : Witnesses G hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) d)
    (games : OriginalGames (h := h) S len (trials U d) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (remaining (q := q) hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
    Reliable m q h hh K e S (originals q A) :=
  raw v pm pq ph (short_options pl pw) (pl.mul (Cover.log_iff.mp pd)) (positive G d)
    fixed small room (Entry.price_poly pw pp) (costed cost) ok.frequent games base actor

theorem raw_layout (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pos : ∀ z, 0 < L z) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Sharing.Supported F hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) d)
    (games : OriginalGames (h := h) S len (trials (tables F pos) d) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (remaining (q := q) hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
    Reliable m q h hh K e S (originals q A) :=
  raw_witness v pm pq ph (Sharing.Compile.width_poly pm pq) pl pd fixed small room
    (Sharing.Compile.build_poly pm pq) (tables_within F pos) (of_profiles pos ok) games base actor

end Raw

section Flex

variable {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_witness (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : PolyBound w) (pl : PolyBound L) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Within U p)
    (ok : Witnesses G hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A) d)
    (games : DerivedGames (h := h) S len (trials U d) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (remaining hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode :=
  flex parse v pm pq ph (short_options pl pw) (pl.mul (Cover.log_iff.mp pd)) (positive G d)
    fixed small room (Entry.price_poly pw pp) (costed cost) ok.frequent games base actor

theorem flex_layout (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pos : ∀ z, 0 < L z) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Sharing.Supported F hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A) d)
    (games : DerivedGames (h := h) S len (trials (tables F pos) d) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (remaining hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode :=
  flex_witness parse v pm pq ph (Sharing.Compile.width_poly pm pq) pl pd fixed small room
    (Sharing.Compile.build_poly pm pq) (tables_within F pos) (of_profiles pos ok) games base actor

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
