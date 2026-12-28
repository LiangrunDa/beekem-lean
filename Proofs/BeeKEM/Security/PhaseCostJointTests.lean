module

public import Proofs.BeeKEM.Security.PhaseCostJointPermit
public import Proofs.BeeKEM.Security.PhaseLearningJointMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter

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
open Teach (Plan Plans)
open Teach.Meter (Code Codes Fast)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (Generator TapeCode Primitive every_valid)
open Lottery.AddressSampler (finite)
open scoped ENNReal
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)
open Lottery (RawPolicy FlexPolicy)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open ByKey (Audit)
open Randomize.Meter (Mode RawPermit FlexPermit rawGames flexGames raw_runs flex_runs)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W w p t : Nat → Nat}
    {C : Teach.Plans bits m q N B W} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

section Adapters

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (J : Cuts q N) (C : Nat → Audit bits q N) (w : Nat → Nat)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))

theorem score_raw (U : Nat → ByKey.Original P bits m q h N B) (A : Actors P bits m) :
    Randomize.raw w (fun i ↦ ByKey.rawTests J (U i) hh e fill pad A) false =
      Randomize.raw w (fun i ↦ Audit.rawTests J (C i) (U i) hh e fill pad A) false := rfl

theorem score_flex (U : Nat → ByKey.Tagged P bits m q h N B)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (A : Wide.Derived.Actors P bits m q) :
    Randomize.flex w (fun i ↦ ByKey.flexTests J (U i) hh e enc fill pad A) false =
      Randomize.flex w (fun i ↦ Audit.flexTests J (C i) (U i) hh e enc fill pad A) false := rfl

end Adapters

variable {D : Schedules J} {U : Codes C} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : Short N) (pp : PolyBound p) (pB : PolyBound B) (pW : Short W)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D) (code : Fast U)

include v pb pm pq ph pn pp pB pW room tape law load code

theorem raw_tests {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames D U T S e h p Z len)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A) (d : Nat) :
    ∃ L : OriginalGames m q h (HeldOut.slots bits q N (T.width m q h) p B d) S e,
      L.Runs (Joint.rawTests J C fill pad (T.positive m q h)
        (Joint.records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
          (T.draws m q h)) hh e (originals q A) p d) := by
  have src := law.exact m q h (G d).independent
  let V := plainTrace D T hh fill pad v src room e A
  have cheap : V.Fast := by
    obtain ⟨u,pu,price⟩ := actor.2
    exact simulate_fast _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph (tape.program pm pq ph)
      ⟨u,pu,Lottery.Audit.original_price price⟩ load
  have small := trials_poly pp d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short pb pq (tape.short pm pq ph)) small
  have fast := raw_fast P h U V (width_pos bits q (T.positive m q h))
    pm pq small pB pW code cheap
  have permit := Raw.build (D := D) (U := U) (T := T) (p := p) (Z := Z) (d := d)
    hh fill pad v src room A base actor tape law code
  refine ⟨rawGames (G d),?_⟩
  rw [Joint.rawTests,score_raw J (fun _ _ _ _ ↦ false)]
  exact raw_runs (hh := hh) pb pm pq ph pn pB short (G d) base actor
    permit load fast Mode.score_fast

theorem flex_tests {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h p Z len enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A) (d : Nat) :
    ∃ L : DerivedGames m q h S enc,
      L.Runs (Joint.flexTests J C fill pad (T.positive m q h)
        (Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
          (Actor.tagged A) (T.draws m q h)) hh e enc (Actor.tagged A) p d) := by
  have src := law.exact m q h (G d).independent
  let V := taggedTrace D T hh fill pad v src room enc parse A
  have cheap : V.Fast := simulate_fast _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph
    (tape.program pm pq ph) actor.2 load
  have small := trials_poly pp d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short pb pq (tape.short pm pq ph)) small
  have fast := flex_fast P h U V (width_pos bits q (T.positive m q h))
    pm pq small pB pW code cheap
  have permit := Flex.build (D := D) (U := U) (T := T) (p := p) (Z := Z) (d := d) (enc := enc)
    hh fill pad v src room A parse base actor tape law code
  refine ⟨flexGames (G d),?_⟩
  rw [Joint.flexTests,score_flex J (fun _ _ _ _ ↦ false)]
  exact flex_runs (hh := hh) pb pm pq ph pn pB short (G d) base actor
    permit load fast Mode.score_fast

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter
