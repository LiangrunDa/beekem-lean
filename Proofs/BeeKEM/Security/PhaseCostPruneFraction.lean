module

public import Proofs.BeeKEM.Security.PhaseCostPruneAdviceMain
public import Proofs.BeeKEM.Security.PhaseLearningPruneFractionFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Pack (Feature Online)
open Pack.Meter (Slicer)
open Cost (Tick)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Lottery (RawPolicy FlexPolicy)
open Compile (OriginalTests DerivedTests)
open Batch.Path
open Advice.Meter (RawGames FlexGames)
open Residual (Amount magnitude)
open scoped ENNReal

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W : Nat → Nat}
    {J : Cuts q N} {F : Fields bits m q N W}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

variable {R : Schedules J} {V : Programs F}
    {K : ∀ z, Keys (P z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pB : PolyBound B) (pW : PolyBound W)
    {ε : Nat → ℝ≥0∞} {err : Amount} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (load : Timely R) (ready : Greedy.Meter.Ready V)
    (rare : UniformSmall (magnitude err))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn pB pW room load ready

include rare in
theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) F B err)
    (G : RawGames h R V ok.positive Z S len e) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Advice.Meter.raw_main v pb pm pq ph pn (groups_poly pm pq pW.clog_two pB) pW fixed small
    room load ready rare G base actor ok.round

theorem raw_full {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Full J hh K e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) F B)
    (G : RawGames h R V ok.positive Z S len e) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Advice.Meter.raw_full v pb pm pq ph pn (groups_poly pm pq pW.clog_two pB) pW fixed small
    room load ready G base actor ok.round

include rare in
theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) F B err)
    (G : FlexGames h R V ok.positive Z S len e enc) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  Advice.Meter.flex_main v pb pm pq ph pn (groups_poly pm pq pW.clog_two pB) pW fixed small
    room load ready rare parse G base actor ok.round

theorem flex_full {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Full J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) F B)
    (G : FlexGames h R V ok.positive Z S len e enc) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  Advice.Meter.flex_full v pb pm pq ph pn (groups_poly pm pq pW.clog_two pB) pW fixed small
    room load ready parse G base actor ok.round

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction.Meter
