module

public import Proofs.BeeKEM.Security.PhaseCostJointBatch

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

variable {bits m q h N B W w t : Nat → Nat} {C : Teach.Plans bits m q N B W}
    {Y : Logs bits m q N w}

section Cost

variable (P : Nat → Suite) (h : Nat → Nat) (U : Codes C)
    (V : PairCode Y) (pw : ∀ z, 0 < w z)

def raw (t : Nat → Nat) : RawGenerators (size w t)
    (fun i z k d ↦ Joint.learn (P z) (h z) (C z k d) k
      (fun j ↦ Y z k d (Learning.select (pw z) (t z) i j))) :=
  fun z k i d ↦ compile (P z) (h z) k (U z k d) (V.gather pw t z k d i)
    (V.gather_value pw t z k d i)

def flex (t : Nat → Nat) : FlexGenerators (size w t)
    (fun i ↦ ByKey.lift (fun z k d ↦ Joint.learn (P z) (h z) (C z k d) k
      (fun j ↦ Y z k d (Learning.select (pw z) (t z) i j)))) :=
  Randomize.Meter.lifted (raw P h U V pw t)

variable (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t)
    (pB : PolyBound B) (pW : Short W) (fast : Fast U) (ready : V.Fast)

include pm pq pt pB pW fast ready

theorem raw_fast : RawFast (raw P h U V pw t) := by
  obtain ⟨p,pp,charged⟩ := fast
  obtain ⟨b,pb,fee⟩ := V.gather_fast pw pt ready
  refine ⟨_,price_poly pm pq pt pB pW pp pb,?_⟩
  intro z k hk i d
  obtain ⟨load,small⟩ := charged z k hk d
  obtain ⟨cost,len⟩ := fee z k hk d i
  have eq := V.gather_value pw t z k d i
  exact ⟨compile_steps _ _ _ _ _ eq load small cost len,compile_within _ _ _ _ _ eq small _⟩

theorem flex_fast : FlexFast (flex P h U V pw t) :=
  Randomize.Meter.lifted_fast _ (raw_fast P h U V pw pm pq pt pB pW fast ready)

end Cost

variable {P : Nat → Suite} {σ : Nat → Type} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable (D : Schedules J) (T : Primitive P)
    (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

def plainTrace (e : ∀ z, (P z).SK ↪ Bits (bits z)) (A : Actor.Original P bits m σ) :=
  simulate D hh fill (fun z ↦ plain (e z)) pad (Lottery.Audit.original q A) (T.program m q h)
    (fun z ↦ every_valid (v z) (src z)) room (fun z ↦ plain_matches (e z))

def taggedTrace (enc : ∀ z, (P z).DK → Bits (bits z)) {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z)) (A : DerivedCode P bits m q σ) :=
  simulate D hh fill (fun z ↦ derived (enc z)) pad A (T.program m q h)
    (fun z ↦ every_valid (v z) (src z)) room (fun z ↦ derived_matches (enc z) (parse z))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter
