module

public import Proofs.BeeKEM.Security.PhaseCostBatchTests
public import Proofs.BeeKEM.Security.PhaseLearningBatchDiagonal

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
    (pn : PolyBound N)
    {ε : Nat → ℝ≥0∞} {err : Amount} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn room tape law load

theorem raw_diagonal {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (reduce : ∀ d, ∃ (B W : Nat → Nat) (C : BatchFit.Plans bits m q N B W)
        (U : Codes C) (err : Amount),
      PolyBound B ∧ PolyBound W ∧ Fast U ∧ UniformSmall (magnitude err) ∧
      Diagonal.Attains J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
        C d err ∧
      Nonempty (Randomize.Meter.RawGames h (Raw D U T S e h Z d) Z false S len e)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨initial⟩⟩ := reduce 0
  apply Diagonal.raw_main J fill pad (T.positive m q h) (law.exact m q h initial.independent)
    v pm pq ph pn fixed small room (Actor.originals_limit q A)
  intro d
  obtain ⟨B,W,C,U,err,pB,pW,code,rare,ok,⟨G⟩⟩ := reduce d
  exact ⟨B,W,C,err,pB,pW,rare,ok,
    raw_at v pb pm pq ph pn.clog_two pB pW room tape law load code d G base actor⟩

theorem flex_diagonal {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (reduce : ∀ d, ∃ (B W : Nat → Nat) (C : BatchFit.Plans bits m q N B W)
        (U : Codes C) (err : Amount),
      PolyBound B ∧ PolyBound W ∧ Fast U ∧ UniformSmall (magnitude err) ∧
      Diagonal.Attains J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)
        C d err ∧
      Nonempty (Randomize.Meter.FlexGames h (Flex D U T S e h Z enc d) Z false S len e enc)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨initial⟩⟩ := reduce 0
  apply Diagonal.flex_main J fill pad (T.positive m q h) (law.exact m q h initial.independent)
    v pm pq ph pn fixed small room parse (Actor.tagged_limit A)
  intro d
  obtain ⟨B,W,C,U,err,pB,pW,code,rare,ok,⟨G⟩⟩ := reduce d
  exact ⟨B,W,C,err,pB,pW,rare,ok,
    flex_at v pb pm pq ph pn.clog_two pB pW room tape law load code parse d G base actor⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter
