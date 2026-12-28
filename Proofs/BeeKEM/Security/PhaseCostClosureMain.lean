module

public import Proofs.BeeKEM.Security.PhaseCostClosureTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter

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

open Teach.Meter (Code Codes Fast compareCost)
open Pack (Labeling Feature)
open Pack.Labeling (Cells Cache sameLog)
open Cost (someOf someOf_steps scanBound scan_poly)
open Select.Meter.Log (some_value)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)
open Learning.Meter (TapeCode)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open MeasureTheory Batch.Path
open scoped ENNReal

open Teach.Meter (fetched)
open Teach.Meter (plainTrace taggedTrace)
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

theorem budget_bounds (J : Cuts q N) (C : Plans bits m q N B W)
    (pp : PolyBound (budget m q B W)) : PolyBound B ∧ PolyBound W := by
  obtain ⟨c,n,bound⟩ := pp
  constructor
  · refine ⟨c,n,fun z hz ↦ le_trans ?_ (bound z hz)⟩
    apply Nat.le_mul_of_pos_right
    exact Nat.add_pos_left (Nat.succ_pos _) _
  refine ⟨c,n,fun z hz ↦ le_trans ?_ (bound z hz)⟩
  have pos := (C z 1 ⟨0,(J z).nonempty (bits z)⟩).pos
  exact ((Nat.le_mul_of_pos_left (W z) (Nat.succ_pos (q z))).trans
    (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_left _ pos)
variable {D : Schedules J} {U : Codes C} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound (budget m q B W))
    {ε : Nat → ℝ≥0∞} {err : Amount} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D) (code : Fast U)
    (rare : UniformSmall (magnitude err))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small rare v pb pm pq ph pn pp room tape law load code

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames D U T S e h (budget m q B W) Z len)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  let ⟨pB,pW⟩ := budget_bounds J C pp
  Closure.raw_main J C fill pad (T.positive m q h) (law.exact m q h (G 0).independent)
    v pm pq ph pn pp pB fixed small room rare (Actor.originals_limit q A) ok
    (raw_tests v pb pm pq ph pn.clog_two pp pB pW.clog_two room tape law load code G base actor)

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h (budget m q B W) Z len enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  let ⟨pB,pW⟩ := budget_bounds J C pp
  Closure.flex_main J C fill pad (T.positive m q h) (law.exact m q h (G 0).independent)
    v pm pq ph pn pp pB fixed small room rare parse (Actor.tagged_limit A) ok
    (flex_tests v pb pm pq ph pn.clog_two pp pB pW.clog_two room tape law load code parse G base actor)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter
