module

public import Proofs.BeeKEM.Security.CommonCostAutoPermit
public import Proofs.BeeKEM.Security.CommonAutoSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (originals originals_limit tagged_limit)
open Varying (height poly_height)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h L : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

section Classes

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

def RawFor (q : Nat → Nat) (W : RawPermit P bits m q L) (Y : RawPolicy P bits m σ)
    (a : Actors P bits m) : Prop :=
  (∃ A, RawPolicy.Allowed Y q A ∧ a = originals q A) ∧
  ∃ (X : Nat → Type) (_ : ∀ z, Countable (X z)) (B : PlainKit P X bits m q L),
    W X B ∧ Fast B ∧ Low (lift (scheme B)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ a z)

def FlexFor (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (W : FlexPermit P bits m q L) (Y : FlexPolicy P bits m q σ) (a : Derived.Actors P bits m q) :
    Prop :=
  (∃ D, FlexPolicy.Allowed Y D ∧ a = Select.Meter.Actor.tagged D) ∧
  ∃ (X : Nat → Type) (_ : ∀ z, Countable (X z)) (C : TaggedKit P X bits m q L),
    W X C ∧ Fast C ∧ Low (scheme C) hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) a

end Classes

variable {M : Nat} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem raw_admitted {W : RawPermit P bits m q L} {Y : RawPolicy P bits m σ}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (G : RawGames hh W Y S len e) (base : Y.base e fill pad)
    {a : Actors P bits m} (ok : RawFor hh K e S q W Y a) :
    Auto.Original hh K e S fill pad (rawGames G) a := by
  obtain ⟨⟨A,actor,rfl⟩,X,c,B,admit,fast,low⟩ := ok
  exact ⟨originals_limit q A,X,c,scheme B,low,raw_accepts pm pq ph pl G base actor admit fast⟩

theorem flex_admitted {W : FlexPermit P bits m q L} {Y : FlexPolicy P bits m q σ}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (G : FlexGames hh W Y S len enc) (base : Y.base enc fill pad)
    {a : Derived.Actors P bits m q} (ok : FlexFor hh K e S enc decode W Y a) :
    Auto.Exported hh K e S fill pad L enc decode (flexGames G) a := by
  obtain ⟨⟨D,actor,rfl⟩,X,c,C,admit,fast,low⟩ := ok
  exact ⟨tagged_limit D,X,c,scheme C,low,flex_accepts pm pq ph pl G base actor admit fast⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {ε : Nat → ℝ≥0∞} (v : Dual.Consistent K S) (pq : PolyBound q) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pq pl fixed small

theorem raw_main {W : RawPermit P bits m q L} {Y : RawPolicy P bits m σ}
    (pm : PolyBound m) (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (G : RawGames hh W Y S len e) (base : Y.base e fill pad)
    (a : Actors P bits m) (ok : RawFor hh K e S q W Y a) :
    UniformSmall (advantage m q h hh K e S a) ∧ Reliable m q h hh K e S a :=
  Auto.original fill pad v pq pl fixed small pm ph room (rawGames G) a
    (raw_admitted pm pq ph pl G base ok)

theorem flex_main {W : FlexPermit P bits m q L} {Y : FlexPolicy P bits m q σ}
    (pm : PolyBound m) (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames hh W Y S len enc) (base : Y.base enc fill pad)
    (a : Derived.Actors P bits m q) (ok : FlexFor hh K e S enc decode W Y a) :
    UniformSmall (Derived.advantage m q h hh K e S a enc decode) ∧
      Derived.Reliable m q h hh K e S a enc decode :=
  Auto.exported fill pad v pq pl fixed small pm ph room parse (flexGames G) a
    (flex_admitted pm pq ph pl G base ok)

theorem raw_secure {W : RawPermit P bits (fun _ ↦ M) q L}
    {Y : RawPolicy P bits (fun _ ↦ M) σ}
    (G : RawGames (Varying.positive q) W Y S len e) (base : Y.base e fill pad) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    let ok := RawFor (Varying.positive q) K e S q W Y
    D.experiment.Secure ok ∧ ∀ A, ok A →
      (D.runs A).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess A) :=
  Plain.secure_full (raw_main v pq pl fixed small (PolyBound.const M) (poly_height pq)
    (fun _ ↦ Nat.lt_succ_self _) G base)

theorem flex_secure {W : FlexPermit P bits (fun _ ↦ M) q L}
    {Y : FlexPolicy P bits (fun _ ↦ M) q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames (Varying.positive q) W Y S len enc) (base : Y.base enc fill pad) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun A ↦ FlexFor (Varying.positive q) K e S enc decode W Y (Derived.actors A)
    D.Secure ok ∧ ∀ A, ok A →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode A).Correct D.law ∧
        UniformSmall (D.excess A) :=
  Derived.secure_full fun A ↦ flex_main v pq pl fixed small (PolyBound.const M)
    (poly_height pq) (fun _ ↦ Nat.lt_succ_self _) parse G base (Derived.actors A)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
