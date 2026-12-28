module

public import Proofs.BeeKEM.Security.PhaseCostPruneAdvicePermit
public import Proofs.BeeKEM.Security.PhaseLearningPruneAdviceMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter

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
open Residual (Amount magnitude)
open scoped ENNReal

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W : Nat → Nat}
    {J : Cuts q N} {F : Fields bits m q N W}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

variable {R : Schedules J} {V : Programs F} {pos : ∀ z, 0 < B z}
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
    (G : RawGames h R V pos Z S len e)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) F B err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Advice.raw_main J F pos v pm pq ph pB pn fixed small room (Actor.originals_limit q A)
    rare ok (rawGames G) (raw_runs pb pm pq ph pn pB pW load ready G base actor)

include rare in
theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h R V pos Z S len e enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) F B err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  Advice.flex_main J F pos v pm pq ph pB pn fixed small room parse (Actor.tagged_limit A)
    rare ok (flexGames G) (flex_runs pb pm pq ph pn pB pW load ready G base actor)

theorem raw_full {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames h R V pos Z S len e)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Full J hh K e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) F B) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  raw_main v pb pm pq ph pn pB pW fixed small room load ready Teach.no_exceptions
    G base actor ok.supported

theorem flex_full {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h R V pos Z S len e enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Full J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) F B) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  flex_main v pb pm pq ph pn pB pW fixed small room load ready Teach.no_exceptions
    parse G base actor ok.supported

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter
