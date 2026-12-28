module

public import Proofs.BeeKEM.Security.PhaseCostBatchFamily
public import Proofs.BeeKEM.Security.PhaseCostJointTests
public import Proofs.BeeKEM.Security.PhaseLearningBatchMain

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

section Permit

variable (D : Schedules J) (U : Codes C) (T : Primitive P)

variable (S : ∀ z, Sources (P z) Unit) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (h : Nat → Nat)

inductive Raw (Z : RawPolicy P bits m σ) (d : Nat) :
    RawPermit P bits m q h N B (BatchFit.rolls bits m q (T.width m q h) B W d) where
  | build {K : ∀ z, Keys (P z)} (hh : ∀ z, 0 < h z)
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
      (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Actor.Original P bits m σ)
      (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
      (tape : T.Fast) (law : T.Law S) (code : Fast U) :
      Raw Z d J D (fun _ _ _ _ ↦ false) _
        (raw P h U (plainTrace D T hh fill pad v src room e A)
          (width_pos bits q (T.positive m q h)) (BatchFit.trials m q B W d)) .score

inductive Flex (Z : FlexPolicy P bits m q σ) (enc : ∀ z, (P z).DK → Bits (bits z)) (d : Nat) :
    FlexPermit P bits m q h N B (BatchFit.rolls bits m q (T.width m q h) B W d) where
  | build {K : ∀ z, Keys (P z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
      (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
      (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : DerivedCode P bits m q σ)
      (parse : ∀ z, Function.LeftInverse (decode z) (e z))
      (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
      (tape : T.Fast) (law : T.Law S) (code : Fast U) :
      Flex Z enc d J D (fun _ _ _ _ ↦ false) _
        (flex P h U (taggedTrace D T hh fill pad v src room enc parse A)
          (width_pos bits q (T.positive m q h)) (BatchFit.trials m q B W d)) .score

def RawGames (Z : RawPolicy P bits m σ) (len : ∀ z, (P z).SK → Nat) :=
  ∀ d, Randomize.Meter.RawGames h (Raw D U T S e h Z d) Z false S len e

def FlexGames (Z : FlexPolicy P bits m q σ) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  ∀ d, Randomize.Meter.FlexGames h (Flex D U T S e h Z enc d) Z false S len e enc

end Permit

variable {D : Schedules J} {U : Codes C} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : Short N) (pB : PolyBound B) (pW : PolyBound W)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D) (code : Fast U)

include v pb pm pq ph pn pB pW room tape law load code

theorem raw_at {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (d : Nat) (G : Randomize.Meter.RawGames h (Raw D U T S e h Z d) Z false S len e)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A) :
    ∃ L : OriginalGames m q h (BatchFit.slots bits m q N (T.width m q h) B W d) S e,
      L.Runs (BatchFit.rawTests J C fill pad (T.positive m q h)
        (Joint.records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
          (T.draws m q h)) hh e (originals q A) d) := by
  have src := law.exact m q h G.independent
  let V := plainTrace D T hh fill pad v src room e A
  have cheap : V.Fast := by
    obtain ⟨u,pu,price⟩ := actor.2
    exact simulate_fast _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph (tape.program pm pq ph)
      ⟨u,pu,Lottery.Audit.original_price price⟩ load
  have small := BatchFit.trials_poly pm pq pB pW d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short pb pq (tape.short pm pq ph)) small
  have fast := raw_fast P h U V (width_pos bits q (T.positive m q h))
    pm pq small pB pW.clog_two code cheap
  have permit := Raw.build (D := D) (U := U) (T := T) (Z := Z) (d := d)
    hh fill pad v src room A base actor tape law code
  refine ⟨rawGames G,?_⟩
  rw [BatchFit.rawTests,score_raw J (fun _ _ _ _ ↦ false)]
  exact raw_runs (hh := hh) pb pm pq ph pn pB short G base actor
    permit load fast Mode.score_fast

theorem flex_at {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (d : Nat) (G : Randomize.Meter.FlexGames h (Flex D U T S e h Z enc d) Z false S len e enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A) :
    ∃ L : DerivedGames m q h S enc,
      L.Runs (BatchFit.flexTests J C fill pad (T.positive m q h)
        (Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
          (Actor.tagged A) (T.draws m q h)) hh e enc (Actor.tagged A) d) := by
  have src := law.exact m q h G.independent
  let V := taggedTrace D T hh fill pad v src room enc parse A
  have cheap : V.Fast := simulate_fast _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph
    (tape.program pm pq ph) actor.2 load
  have small := BatchFit.trials_poly pm pq pB pW d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short pb pq (tape.short pm pq ph)) small
  have fast := flex_fast P h U V (width_pos bits q (T.positive m q h))
    pm pq small pB pW.clog_two code cheap
  have permit := Flex.build (D := D) (U := U) (T := T) (Z := Z) (d := d) (enc := enc)
    hh fill pad v src room A parse base actor tape law code
  refine ⟨flexGames G,?_⟩
  rw [BatchFit.flexTests,score_flex J (fun _ _ _ _ ↦ false)]
  exact flex_runs (hh := hh) pb pm pq ph pn pB short G base actor
    permit load fast Mode.score_fast

theorem raw_tests {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames D U T S e h Z len)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A) (d : Nat) :
    ∃ L : OriginalGames m q h (BatchFit.slots bits m q N (T.width m q h) B W d) S e,
      L.Runs (BatchFit.rawTests J C fill pad (T.positive m q h)
        (Joint.records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
          (T.draws m q h)) hh e (originals q A) d) :=
  raw_at v pb pm pq ph pn pB pW room tape law load code d (G d) base actor

theorem flex_tests {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h Z len enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A) (d : Nat) :
    ∃ L : DerivedGames m q h S enc,
      L.Runs (BatchFit.flexTests J C fill pad (T.positive m q h)
        (Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
          (Actor.tagged A) (T.draws m q h)) hh e enc (Actor.tagged A) d) :=
  flex_at v pb pm pq ph pn pB pW room tape law load code parse d (G d) base actor

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter
