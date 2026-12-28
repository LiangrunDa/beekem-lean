module

public import Proofs.BeeKEM.Security.CommonIntervalAdvice
public import Proofs.BeeKEM.Security.CommonCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged)
open Compile (Catalog Schedule Readers ReadTime CheckTime OriginalTests DerivedTests)
open Compile.Coverage (RawPair FlexPair)

variable {P : Nat → Suite} {bits m q h a w : Nat → Nat} {σ : Nat → Type}
    {C : Catalog m q w} {use : Schedule m} {r : Residual.Rules m}
    {U : Readers use} {R : Compile.Checks r}

structure ValidChecks (q : Nat → Nat) (U : Readers use) (R : Compile.Checks r) : Prop where
  eligible : Sample.Eligible r
  access : ∃ p, PolyBound p ∧ ReadTime U p
  check : ∃ v, PolyBound v ∧ CheckTime R q v

theorem check_all (m q : Nat → Nat) :
    ValidChecks q (Compile.unrestrictedReaders m) (Compile.unconditional m) :=
  ⟨Sample.unrestricted_eligible, ⟨_, PolyBound.const 1, Compile.read_all m⟩,
    ⟨_, PolyBound.const 1, Compile.unconditional_cost m q⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

variable (T : Picks C a) (dual : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pa : PolyBound a) (fixed : Dual.Fixed S ε) (tiny : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z) (valid : ValidChecks q U R)

include dual pm pq ph pa fixed tiny room valid

theorem raw_family {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}
    (reads : ∀ z k, 1 ≤ k → Public.Reads (Sample.accesses (use z k)) (originals q A z))
    (rare : Sample.Rare C use r hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ originals q A z) a)
    (games : OriginalTests S len (RawPair (Advice.search (compact T) U) R X h) X.unit e)
    (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  have pl := width_poly pm pq pa
  obtain ⟨_, pp, access⟩ := valid.access
  obtain ⟨_, pv, check⟩ := valid.check
  exact Compile.Coverage.raw (hh := hh) (A := A) (X := X) (fill := fill) (pad := pad)
    dual pm pq ph pl.clog_two pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (Nat.one_mul _).symm)
    fixed tiny room (Advice.cost_poly pm pq pl pp) pv (Advice.bounded (compact T) access) check
    (fun z k ok ↦ ⟨_, Mass.menu _ k (use z k) (valid.eligible z k ok), reads z k ok⟩)
    (small T rare) games base actor

theorem flex_family {X : FlexPolicy P bits m q σ} {B : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ z k, 1 ≤ k → ∀ t, Public.Reads (Sample.accesses (use z k)) (tagged B z t))
    (rare : Sample.Rare C use r hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S
      (tagged B) a)
    (games : DerivedTests S len (FlexPair (Advice.search (compact T) U) R X h) X.unit enc)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode := by
  have pl := width_poly pm pq pa
  obtain ⟨_, pp, access⟩ := valid.access
  obtain ⟨_, pv, check⟩ := valid.check
  exact Compile.Coverage.flex (hh := hh) (B := B) (X := X) (fill := fill) (pad := pad)
    dual pm pq ph pl.clog_two pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (Nat.one_mul _).symm)
    fixed tiny room (Advice.cost_poly pm pq pl pp) pv (Advice.bounded (compact T) access) check
    parse (fun z k ok ↦ ⟨_, Mass.menu _ k (use z k) (valid.eligible z k ok), reads z k ok⟩)
    (small T rare) games base actor

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu
