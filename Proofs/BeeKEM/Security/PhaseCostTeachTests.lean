module

public import Proofs.BeeKEM.Security.PhaseCostTeachPermit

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
      L.Runs (Teach.rawTests J C fill pad (T.positive m q h)
        (records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
          (T.draws m q h)) hh e (originals q A) p d) := by
  have src := law.exact m q h (G d).independent
  let V := plainTrace D T hh fill pad v src room e A
  have cheap : V.price := by
    obtain ⟨u,pu,price⟩ := actor.2
    exact simulate_fast _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph (tape.program pm pq ph)
      ⟨u,pu,Lottery.Audit.original_price price⟩ load
  have small := trials_poly pp d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short pb pq (tape.short pm pq ph)) small
  have fast := raw_fast P h U V (width_pos bits q (T.positive m q h))
    pm pq small pB.clog_two pW code cheap
  have permit := Raw.build (D := D) (U := U) (T := T) (p := p) (Z := Z) (d := d)
    hh fill pad v src room A base actor tape law code
  exact ⟨rawGames (G d),raw_runs pb pm pq ph pn pB short (G d) base actor
    permit load fast Mode.score_fast⟩

theorem flex_tests {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h p Z len enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A) (d : Nat) :
    ∃ L : DerivedGames m q h S enc,
      L.Runs (Teach.flexTests J C fill pad (T.positive m q h)
        (records J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
          (Actor.tagged A) (T.draws m q h)) hh e enc (Actor.tagged A) p d) := by
  have src := law.exact m q h (G d).independent
  let V := taggedTrace D T hh fill pad v src room enc parse A
  have cheap : V.price := simulate_fast _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph
    (tape.program pm pq ph) actor.2 load
  have small := trials_poly pp d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short pb pq (tape.short pm pq ph)) small
  have fast := flex_fast P h U V (width_pos bits q (T.positive m q h))
    pm pq small pB.clog_two pW code cheap
  have permit := Flex.build (D := D) (U := U) (T := T) (p := p) (Z := Z) (d := d) (enc := enc)
    hh fill pad v src room A parse base actor tape law code
  exact ⟨flexGames (G d),flex_runs pb pm pq ph pn pB short (G d) base actor
    permit load fast Mode.score_fast⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter
