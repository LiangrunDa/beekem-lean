module

public import Proofs.BeeKEM.Security.PhaseCostLearningSource
public import Proofs.BeeKEM.Security.PhaseLearningValidation
public import Proofs.BeeKEM.Security.LotteryCostEvidence

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice)
open Lottery.AddressSampler (finite)
open scoped ENNReal

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N w : Nat → Nat}
    {J : Cuts q N} {X : Drawers P m q h w}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (D : Schedules J) (hh : ∀ z, 0 < h z)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (V : TapeCode X) (v : Dual.Consistent K S) (src : HeldOut.Exact X S)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (g : ∀ z, MapKey (P z) (bits z)) (go : ∀ z, Wide.Select.Matches (g z) (e z) (f z))
    (A : DerivedCode P bits m q σ)

def learn : BasicCode (fromTrace P h (records J hh K e f (Actor.tagged A) X)) :=
  traceCode P h (simulate D hh fill g pad A V
    (fun z ↦ every_valid (v z) (src z)) room go)

variable (pb : PolyBound bits) (pn : Short N) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (cheap : V.Fast) (load : Timely D)

include pb pn pm pq ph cheap load in
theorem learn_fast (actor : ∃ u, PolyBound u ∧ FlexPrice u A) :
    BasicFast (learn D hh fill pad V v src room g go A) :=
  trace_fast _ _ _ pm pq (simulate_fast D hh fill g pad A V _ room go
    pb pn pm pq ph cheap actor load)

variable (B : Actor.Original P bits m σ)
    (enc : ∀ z, (P z).DK → Bits (bits z))
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))

def rawTraining (e : ∀ z, (P z).SK ↪ Bits (bits z)) :
    BasicCode (fromTrace P h (records J hh K e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ Actor.originals q B z) X)) :=
  learn D hh fill pad V v src room (fun z ↦ plain (e z)) (fun z ↦ plain_matches (e z))
    (Lottery.Audit.original q B)

def flexTraining :
    TaggedCode (Learning.lift (fromTrace P h (records J hh K e
      (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A) X))) :=
  lifted (learn D hh fill pad V v src room (fun z ↦ derived (enc z))
    (fun z ↦ derived_matches (enc z) (parse z)) A)

include pb pn pm pq ph cheap load

theorem rawTraining_fast (actor : ∃ u, PolyBound u ∧ Actor.RawPrice q u B) :
    BasicFast (rawTraining D hh fill pad V v src room B e) := by
  obtain ⟨u,pu,price⟩ := actor
  exact learn_fast _ _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph cheap load
    ⟨u,pu,Lottery.Audit.original_price price⟩

theorem flexTraining_fast (actor : ∃ u, PolyBound u ∧ FlexPrice u A) :
    TaggedFast (flexTraining D hh fill pad V v src room A enc parse) :=
  lifted_fast (learn_fast _ _ _ _ _ _ _ _ _ _ _ pb pn pm pq ph cheap load actor)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
