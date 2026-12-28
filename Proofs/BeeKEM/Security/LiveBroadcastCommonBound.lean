module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonCost
public import Proofs.BeeKEM.Security.CommonIntervalConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Family

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged originals_limit tagged_limit)
open Common.Compile (OriginalGames DerivedGames)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h p more : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat} {a : ∀ z, User (m z)}

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (enough : ∀ z, edge (p z) (more z) ≤ q z + 1)

include v pm pq ph fixed small room enough

theorem raw_family {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}
    (games : OriginalGames (h := h) S len (engine a p more q) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A)
    (behavior : ∀ z, Policy (a z) (p z) (more z) (originals q A z)) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  have ok : Original a p more q (originals q A) := ⟨originals_limit q A, enough, behavior⟩
  have result := Common.Compile.raw_menu (hh := hh) (A := A) (X := X)
    (fill := fill) (pad := pad) v pm pq ph (PolyBound.const 1) fixed small room
    (build_poly pm pq) (PolyBound.const 1) (build_time a p more q) (Common.Compile.read_all m)
    (fun _ _ _ ↦ Common.Interval.reads_all _) games base actor
  exact ⟨result.1.mpr (raw_small hh K e S ok), result.2⟩

theorem flex_family {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedGames (h := h) S len (engine a p more q) X enc)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X A)
    (behavior : ∀ z tag, Policy (a z) (p z) (more z) (tagged A z tag)) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  have ok : Allowed a p more (tagged A) := ⟨tagged_limit A, enough, behavior⟩
  have result := Common.Compile.flex_menu (hh := hh) (A := A) (X := X)
    (fill := fill) (pad := pad) (enc := enc) v pm pq ph (PolyBound.const 1) fixed small room
    (build_poly pm pq) (PolyBound.const 1) (build_time a p more q) (Common.Compile.read_all m)
    parse (fun _ _ _ _ ↦ Common.Interval.reads_all _) games base actor
  exact ⟨result.1.mpr (flex_small hh K e S enc decode ok), result.2⟩

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
