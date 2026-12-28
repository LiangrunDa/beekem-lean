module

public import Proofs.BeeKEM.Security.CommonCostVisiblePolicy
public import Proofs.BeeKEM.Security.CommonVisibleMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Compile (OriginalTests DerivedTests)
open Select.Meter.Actor (DerivedCode originals originals_limit tagged_limit)
open Lottery (RawPolicy FlexPolicy)
open Residual (Close rawTotal flexTotal)
open Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Route.Meter (Designs Implement)

variable {X : Nat → Type} {m q h L M B bits : Nat → Nat}
    {J : Designs X m q L M} {V : Implement J}

variable {P : Nat → Suite} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {pick : Originals P X m q h L} {tag : Variants P X m q h L}
    {U : Choose pick} {T : ChooseTag tag}

section OriginalOutput

variable {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}

abbrev RawGames (V : Implement J) (U : Choose pick) (Y : RawPolicy P bits m σ)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len (RawCert V U Y) Y.unit e

def rawGames (G : RawGames V U Y S len e) : OriginalGames m q h L S e where
  len := len
  fastH := OriginalTests.Key (RawCert V U Y) Y.unit
  fastE := OriginalTests.Cipher (RawCert V U Y) Y.unit
  fastO := OriginalTests.Output (RawCert V U Y) Y.unit
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se
  output := G.output

theorem raw_runs (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (ready : RawBudget V U) (G : RawGames V U Y S len e)
    (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    (rawGames G).Runs (Visible.rawSeries J hh fill pad pick e (originals q A)) := by
  obtain ⟨a,b,c⟩ := raw_permits hh e fill pad pm pq ph ready Y A base actor
  exact ⟨a,b,c⟩

end OriginalOutput

section DerivedOutput

variable {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}

abbrev FlexGames (V : Implement J) (T : ChooseTag tag) (Y : FlexPolicy P bits m q σ)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len (FlexCert V T Y) Y.unit enc

def flexGames (G : FlexGames V T Y S len enc) : DerivedGames m q h S enc where
  len := len
  fastH := DerivedTests.Key (FlexCert V T Y) Y.unit
  fastE := DerivedTests.Cipher (FlexCert V T Y) Y.unit
  uniformKey := G.uniformKey
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se

theorem flex_runs (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (ready : FlexBudget V T) (G : FlexGames V T Y S len enc)
    (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    (flexGames G).Runs (Visible.flexSeries J hh fill pad tag enc (Select.Meter.Actor.tagged A)) := by
  obtain ⟨a,b⟩ := flex_permits hh enc fill pad pm pq ph ready Y A base actor
  exact ⟨a,b⟩

end DerivedOutput

variable
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph fixed small room

section General

variable [∀ z, Countable (X z)] {R : Routes P X m q h}
    (pb : PolyBound B) (pos : ∀ z, 0 < M z) (size : ∀ z, L z = M z * B z)

include pb pos size

theorem raw_one {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}
    (ready : RawBudget V U) (valid : Valid R J S (fun z _ ↦ originals q A z))
    (choose : ∀ z k, 1 ≤ k → ∀ r, Visible.RawReady (R z k) (branch (J z k) r) (K z) (pick z k r))
    (G : RawGames V U Y S len e) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    Close (rawTotal m q h hh K e S (originals q A))
      (residual R J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) ∧
      Reliable m q h hh K e S (originals q A) :=
  Visible.raw_one v pm pq ph pb pos size fixed small room (originals_limit q A) valid choose
    (rawGames G) (raw_runs pm pq ph ready G base actor)

theorem flex_one {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (ready : FlexBudget V T) (valid : Valid R J S (Select.Meter.Actor.tagged A))
    (choose : ∀ z k, 1 ≤ k → ∀ r, Visible.FlexReady (R z k) (branch (J z k) r) (K z) (tag z k r))
    (G : FlexGames V T Y S len enc) (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    Close (flexTotal hh K e S (Select.Meter.Actor.tagged A) enc decode)
      (residual R J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
        (Select.Meter.Actor.tagged A)) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode :=
  Visible.flex_one v pm pq ph pb pos size fixed small room parse (tagged_limit A) valid choose
    (flexGames G) (flex_runs pm pq ph ready G base actor)

end General

section Catalogs

variable (pl : PolyBound L)

include pl

theorem raw_main {C : PlainCatalogs P m q h L} {V : Implement (branches C)}
    {U : Choose (pickRaw C)} {Y : RawPolicy P bits m σ} {A : Select.Meter.Actor.Original P bits m σ}
    (ready : RawBudget V U)
    (ok : Covered (fun z k _ ↦ C z k) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z))
    (G : RawGames V U Y S len e) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Visible.raw_main v pm pq ph pl fixed small room C (originals_limit q A) ok
    (rawGames G) (raw_runs pm pq ph ready G base actor)

theorem flex_main {C : TagCatalogs P m q h L} {V : Implement (variants C)}
    {T : ChooseTag (pickFlex C)} {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (ready : FlexBudget V T)
    (ok : Covered C hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Select.Meter.Actor.tagged A))
    (G : FlexGames V T Y S len enc) (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Select.Meter.Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Select.Meter.Actor.tagged A) enc decode) :=
  Visible.flex_main v pm pq ph pl fixed small room C parse (tagged_limit A) ok
    (flexGames G) (flex_runs pm pq ph ready G base actor)

end Catalogs

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter
