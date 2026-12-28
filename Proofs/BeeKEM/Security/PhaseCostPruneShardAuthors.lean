module

public import Proofs.BeeKEM.Security.PhaseCostPruneShardRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N : Nat → Nat}
    {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {D : Schedules J} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N)
    {ε : Nat → ℝ≥0∞} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn room tape law load

open Pack (Feature)

theorem raw_authors {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : ∀ d, Nonempty (Randomize.Meter.RawGames h
      (Prune.Meter.Raw D (codes (authorPrograms bits m q N) 0 d) T S e h Z d) Z false S len e))
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : ∀ z k, 1 ≤ k → ∀ u, Separated (Feature.author (m z) (q z)) k
      (Joint.scored k (Joint.outputs J hh K e (fun _ ↦ Data.unchanged)
        (fun z _ ↦ originals q A z) z k u))) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  apply raw_full v pb pm pq ph pn (pm.add (PolyBound.const 2)) (pm.add (PolyBound.const 2))
    (pq.add (PolyBound.const 1)) fixed small room tape law load
    (author_ready bits m N pq) G base actor
  exact full_rows_iff.mpr ok

theorem flex_authors {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : ∀ d, Nonempty (Randomize.Meter.FlexGames h
      (Prune.Meter.Flex D (codes (authorPrograms bits m q N) 0 d) T S e h Z enc d)
      Z false S len e enc))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : ∀ z k, 1 ≤ k → ∀ u, Separated (Feature.author (m z) (q z)) k
      (Joint.scored k (Joint.outputs J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
        (Actor.tagged A) z k u))) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  apply flex_full v pb pm pq ph pn (pm.add (PolyBound.const 2)) (pm.add (PolyBound.const 2))
    (pq.add (PolyBound.const 1)) fixed small room tape law load
    (author_ready bits m N pq) parse G base actor
  exact full_rows_iff.mpr ok

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter
