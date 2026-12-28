module

public import Proofs.BeeKEM.Security.SelectLevelsGraphFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (small : Negligible S.honestError) (sparse : Sparse S)
include pm pq ph sparse

theorem flex_graph_batches (pick : FlexChoice P bits m q) :
    FlexBatches hh S pick ↔ ∀ T, Passes q (flexClear hh S (pick T) T) :=
  forall_congr' fun T ↦ flex_graph_iff hh S (pick T) T pm pq ph sparse

theorem raw_graph_batches (pick : RawChoice P bits m q) :
    RawBatches hh S pick ↔ ∀ A, Passes q (rawClear hh S (pick A) A) :=
  forall_congr' fun A ↦ raw_graph_iff hh S (pick A) A pm pq ph sparse

include room ok

section
variable {pick : FlexChoice P bits m q}
    (secure : Paper.Menu.Core S q reveal (flexCatalog hh S pick))
    (pass : ∀ T, Passes q (flexClear hh S (pick T) T))
include secure pass

theorem flex_graph_test : Target.FlexTest hh S m q :=
  flex_batches_test pm pq ph room ok secure ((flex_graph_batches pm pq ph sparse pick).mpr pass)

include small in
theorem flex_graph : FlexAll hh S m q :=
  flex_batches pm pq ph room ok small secure ((flex_graph_batches pm pq ph sparse pick).mpr pass)
end

section
variable {pick : RawChoice P bits m q}
    (secure : Paper.Menu.Core S q reveal (rawCatalog hh S pick)) (extra : SampledRoot hh S pick)
    (pass : ∀ A, Passes q (rawClear hh S (pick A) A))
include secure extra pass

theorem raw_graph_test : Target.RawTest hh S m q :=
  raw_batches_test pm pq ph room ok secure extra ((raw_graph_batches pm pq ph sparse pick).mpr pass)

include small in
theorem raw_graph : RawAll hh S m q :=
  raw_batches pm pq ph room ok small secure extra ((raw_graph_batches pm pq ph sparse pick).mpr pass)
end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
