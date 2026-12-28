module

public import Proofs.BeeKEM.Security.CommonIntervalConcrete
public import Proofs.BeeKEM.Security.CommonIntervalCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

open MeasureTheory IdealSecret Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged)
open Compile (Schedule Readers ReadTime OriginalGames DerivedGames)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h p : Nat → Nat} {σ : Nat → Type}
    {use : Schedule m} {U : Readers use}

def engine (q : Nat → Nat) {use : Schedule m} (U : Readers use) :=
  Compile.search (builders m q) U

theorem cost (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) (access : ReadTime U p) :
    ∃ b, PolyBound b ∧ Compile.Engine.Bounded (engine q U) b :=
  ⟨_, total_poly pm pq pp, total_time access⟩

theorem uniform_of_zero {a : Residual.Amount} (zero : ∀ z k, 1 ≤ k → a z k = 0) :
    UniformSmall (Residual.magnitude a) :=
  ⟨_, Negligible.zero, fun z k pos ↦ by simp [Residual.magnitude, zero z k pos]⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (access : ReadTime U p)

include v pm pq ph fixed small room pp access

theorem raw_family {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}
    (reads : ∀ z k, 1 ≤ k → Public.Reads (fun a c ↦ use z k a c = true) (originals q A z))
    (games : OriginalGames (h := h) S len (engine q U) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A)
    (cover : ∀ z k, 1 ≤ k → Covered (q := q z) (hh z) (K z) (e z) Data.unchanged (S z)
      (fun _ ↦ originals q A z) k (use z k)) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  have result := Compile.raw_menu (hh := hh) (A := A) (X := X) (fill := fill) (pad := pad)
    v pm pq ph (size_poly pm pq) fixed small room
    (build_poly pm pq) pp (build_time m q) access reads games base actor
  exact ⟨result.1.mpr (uniform_of_zero fun z k pos ↦ (cover z k pos).gap), result.2⟩

theorem flex_family {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ z k, 1 ≤ k → ∀ t, Public.Reads (fun a c ↦ use z k a c = true) (tagged A z t))
    (games : DerivedGames (h := h) S len (engine q U) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A)
    (cover : ∀ z k, 1 ≤ k → Covered (hh z) (K z) (e z)
      (Derived.transform (enc z) (decode z)) (S z) (tagged A z) k (use z k)) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  have result := Compile.flex_menu (hh := hh) (A := A) (X := X) (enc := enc)
    (fill := fill) (pad := pad) v pm pq ph (size_poly pm pq) fixed small room
    (build_poly pm pq) pp (build_time m q) access parse reads games base actor
  exact ⟨result.1.mpr (uniform_of_zero fun z k pos ↦ (cover z k pos).gap), result.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
