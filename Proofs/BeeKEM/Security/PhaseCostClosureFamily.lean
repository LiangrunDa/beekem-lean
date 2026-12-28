module

public import Proofs.BeeKEM.Security.PhaseCostClosurePlan
public import Proofs.BeeKEM.Security.PhaseLearningClosureFamily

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
variable {bits m q h N B W w t : Nat → Nat} {C : Plans bits m q N B W}
    {Y : Records bits m q N w}

variable (P : Nat → Suite) (h : Nat → Nat) (U : Codes C)
    (V : TraceCode Y) (pw : ∀ z, 0 < w z)

def raw (t : Nat → Nat) : RawGenerators (size w t) (fit P h C Y pw t) :=
  fun z k i d ↦ emit true (P z) (h z) (U z k d) (V.gather pw t z k d i)
    (fetched V pw t z k i d)

def flex (t : Nat → Nat) :
    FlexGenerators (size w t) (fun i ↦ ByKey.lift (fit P h C Y pw t i)) :=
  Randomize.Meter.lifted (raw P h U V pw t)

variable (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t)
    (pB : PolyBound B) (pW : Short W) (fast : Fast U) (price : V.price)

include pm pq pt pB pW fast price

theorem raw_fast : RawFast (raw P h U V pw t) := by
  obtain ⟨p,pp,charged⟩ := fast
  obtain ⟨b,pb,fee⟩ := V.gather_fast pw pt price
  refine ⟨_,effort_poly pm pq pt pB pW pp pb,?_⟩
  intro z k hk i d
  obtain ⟨load,small⟩ := charged z k hk d
  obtain ⟨cost,len⟩ := fee z k hk d i
  have eq := fetched V pw t z k i d
  exact ⟨emit_steps true _ _ _ _ eq load small cost len,emit_within true _ _ _ _ eq small _⟩

theorem flex_fast : FlexFast (flex P h U V pw t) :=
  Randomize.Meter.lifted_fast _ (raw_fast P h U V pw pm pq pt pB pW fast price)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter
