module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookAverage
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookLow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Book

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Residual (magnitude Amount)
open Phase.Auto (BoundAt Estimate)
open scoped ENNReal

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem raw_term (j : Nat) (b : Bool) (z k : Nat) :
    Randomize.rawTerm (H.rawTests hh S A j) S.S b z k =
    Phase.Auto.rawTerm (N := fun _ ↦ 1) (L := L) (ByKey.rawTests (cuts q)
      (H.choices P bits h j) hh S.e S.fill S.pad
      (rawPlayer q (A (clipped q z k)) j)) S.S b z k := by
  unfold Randomize.rawTerm Phase.Auto.rawTerm rawTests
  rfl

theorem flex_term (j : Nat) (b : Bool) (z k : Nat) :
    Randomize.flexTerm (H.flexTests hh S T j) S.S b z k =
    Phase.Auto.flexTerm (N := fun _ ↦ 1) (L := L) (ByKey.flexTests (cuts q)
      (ByKey.lift (H.choices P bits h j)) hh S.e S.enc S.fill S.pad
      (flexPlayer (T (clipped q z k)) j)) S.S b z k := by
  unfold Randomize.flexTerm Phase.Auto.flexTerm flexTests
  rfl

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
