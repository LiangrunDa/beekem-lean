module

public import Proofs.BeeKEM.Security.PhaseCostTeachFamily
public import Proofs.BeeKEM.Security.PhaseLearningTeachMain
public import Proofs.BeeKEM.Security.PhaseCostLearningDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter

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
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)
open Learning.Meter (TapeCode)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open MeasureTheory Batch.Path
open scoped ENNReal

open Learning.Meter (Primitive simulate simulate_fast every_valid)
open Lottery (RawPolicy FlexPolicy)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open ByKey (Audit)
open Randomize.Meter (Mode RawPermit FlexPermit rawGames flexGames raw_runs flex_runs)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W w p t : Nat → Nat}
    {C : Plans bits m q N B W} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable (D : Schedules J) (U : Codes C) (T : Primitive P)
    (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

def plainTrace (e : ∀ z, (P z).SK ↪ Bits (bits z)) (A : Actor.Original P bits m σ) :
    TraceCode (records J hh K e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) (T.draws m q h)) :=
  simulate D hh fill (fun z ↦ plain (e z)) pad (Lottery.Audit.original q A) (T.program m q h)
    (fun z ↦ every_valid (v z) (src z)) room (fun z ↦ plain_matches (e z))

def taggedTrace (enc : ∀ z, (P z).DK → Bits (bits z)) {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z)) (A : DerivedCode P bits m q σ) :
    TraceCode (records J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) (T.draws m q h)) :=
  simulate D hh fill (fun z ↦ derived (enc z)) pad A (T.program m q h)
    (fun z ↦ every_valid (v z) (src z)) room (fun z ↦ derived_matches (enc z) (parse z))

variable (S : ∀ z, Sources (P z) Unit) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (h p : Nat → Nat)

inductive Raw (Z : RawPolicy P bits m σ) (d : Nat) :
    RawPermit P bits m q h N B (HeldOut.rolls bits q (T.width m q h) p d) where
  | build {K : ∀ z, Keys (P z)} (hh : ∀ z, 0 < h z)
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
      (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Actor.Original P bits m σ)
      (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
      (tape : T.Fast) (law : T.Law S) (code : Fast U) :
      Raw Z d J D (fun _ _ _ _ ↦ false) _
        (raw P h U (plainTrace D T hh fill pad v src room e A)
          (width_pos bits q (T.positive m q h)) (trials p d)) .score

inductive Flex (Z : FlexPolicy P bits m q σ) (enc : ∀ z, (P z).DK → Bits (bits z)) (d : Nat) :
    FlexPermit P bits m q h N B (HeldOut.rolls bits q (T.width m q h) p d) where
  | build {K : ∀ z, Keys (P z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
      (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
      (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : DerivedCode P bits m q σ)
      (parse : ∀ z, Function.LeftInverse (decode z) (e z))
      (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
      (tape : T.Fast) (law : T.Law S) (code : Fast U) :
      Flex Z enc d J D (fun _ _ _ _ ↦ false) _
        (flex P h U (taggedTrace D T hh fill pad v src room enc parse A)
          (width_pos bits q (T.positive m q h)) (trials p d)) .score

def RawGames (Z : RawPolicy P bits m σ) (len : ∀ z, (P z).SK → Nat) :=
  ∀ d, Randomize.Meter.RawGames h (Raw D U T S e h p Z d) Z false S len e

def FlexGames (Z : FlexPolicy P bits m q σ) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  ∀ d, Randomize.Meter.FlexGames h (Flex D U T S e h p Z enc d) Z false S len e enc

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter
