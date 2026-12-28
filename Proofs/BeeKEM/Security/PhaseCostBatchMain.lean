module

public import Proofs.BeeKEM.Security.PhaseCostBatchTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Joint (Pair combine)
open Pack (Feature Labeling)
open Pack.Labeling (Cache)
open Teach.Closure.Meter (Store Represents precompute precompute_steps prePrice indexPrice index_poly
  compile_value compile_steps lookup_value lookup_steps readPrice read_poly)
open Joint.Meter (Sized filterBoth filterBoth_value filterBoth_steps filterBoth_log filter_poly
  filterCost PairCode)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (Generator TapeCode Primitive every_valid)
open Lottery.AddressSampler (finite)
open scoped ENNReal
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)
open Joint.Meter (plainTrace taggedTrace simulate_fast score_raw score_flex)
open Lottery (RawPolicy FlexPolicy)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open ByKey (Audit)
open Randomize.Meter (Mode RawPermit FlexPermit rawGames flexGames raw_runs flex_runs)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W w p t : Nat → Nat}
    {C : BatchFit.Plans bits m q N B W} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {D : Schedules J} {U : Codes C} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pB : PolyBound B) (pW : PolyBound W)
    {ε : Nat → ℝ≥0∞} {err : Amount} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D) (code : Fast U)
    (rare : UniformSmall (magnitude err))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn pB pW room tape law load code

theorem raw_of_empirical {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames D U T S e h Z len)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Learns J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C (T.draws m q h)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  BatchFit.raw_of_empirical J C fill pad (T.positive m q h) (law.exact m q h (G 0).independent)
    v pm pq ph pn pB fixed small room (Actor.originals_limit q A) ok
    (raw_tests v pb pm pq ph pn.clog_two pB pW room tape law load code G base actor)

theorem flex_of_empirical {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h Z len enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Learns J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C (T.draws m q h)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  BatchFit.flex_of_empirical J C fill pad (T.positive m q h) (law.exact m q h (G 0).independent)
    v pm pq ph pn pB fixed small room parse (Actor.tagged_limit A) ok
    (flex_tests v pb pm pq ph pn.clog_two pB pW room tape law load code parse G base actor)

include rare

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames D U T S e h Z len)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Teachable J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  BatchFit.raw_main J C fill pad (T.positive m q h) (law.exact m q h (G 0).independent)
    v pm pq ph pn pB pW fixed small room rare (Actor.originals_limit q A) ok
    (raw_tests v pb pm pq ph pn.clog_two pB pW room tape law load code G base actor)

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h Z len enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Teachable J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  BatchFit.flex_main J C fill pad (T.positive m q h) (law.exact m q h (G 0).independent)
    v pm pq ph pn pB pW fixed small room rare parse (Actor.tagged_limit A) ok
    (flex_tests v pb pm pq ph pn.clog_two pB pW room tape law load code parse G base actor)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter
