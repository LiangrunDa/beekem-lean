module

public import Proofs.BeeKEM.Security.PhaseCostLearningPermit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open ByKey (Audit)
open Randomize.Meter (RawPermit FlexPermit rawGames flexGames raw_runs flex_runs raw_accepts flex_accepts)
open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Lottery (RawPolicy FlexPolicy)
open Grouped.Meter (Schedules Timely)
open Phase.Auto (Cuts)

open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N w p t : Nat → Nat}
    {C : Audit bits q N} {both : Bool} {X : Checks C both}
    {J : Cuts q N} {D : Schedules J}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    (pw : ∀ z, 0 < w z) (sw : Short w) (pb : PolyBound bits)
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {ε : Nat → ℝ≥0∞} {err : Amount}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (rare : UniformSmall (magnitude err))

include v pm pq ph pn pp fixed small room rare sw pb

theorem raw_main {W : BasicPermit P bits m q h N w} {Y : RawPolicy P bits m σ}
    {R : Basic P bits m q h N w} {V : BasicCode R} {A : Actor.Original P bits m σ}
    (G : RawGames pw p W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J D C R V X) (load : Timely D)
    (fast : BasicFast V) (bit : X.Fast)
    (ok : Fits J (Learning.lift R) hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) C p err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Learning.raw_main J C fill pad pw v pm pq ph pn pp fixed small room rare R
    (Actor.originals_limit q A) ok
    (raw_tests pb pm pq ph pn.clog_two pp pw sw G base actor admit load fast bit)

theorem flex_main {W : TaggedPermit P bits m q h N w} {Y : FlexPolicy P bits m q σ}
    {R : Tagged P bits m q h N w} {V : TaggedCode R} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames pw p W Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) (admit : W J D C R V X) (load : Timely D)
    (fast : TaggedFast V) (bit : X.Fast)
    (ok : Fits J R hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C p err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  Learning.flex_main J C fill pad pw v pm pq ph pn pp fixed small room rare R parse
    (Actor.tagged_limit A) ok
    (flex_tests pb pm pq ph pn.clog_two pp pw sw G base actor admit load fast bit)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
