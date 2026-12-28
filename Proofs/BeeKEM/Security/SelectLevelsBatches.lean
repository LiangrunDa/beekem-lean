module

public import Proofs.BeeKEM.Security.SelectLevelsChosen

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

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexCatalog (pick : FlexChoice P bits m q) :=
  fun T ↦ flexSampled hh S (pick T) T

noncomputable def rawCatalog (pick : RawChoice P bits m q) :=
  fun A ↦ rawSampled hh S (pick A) A

def FlexRemainder (pick : FlexChoice P bits m q) : Prop :=
  ∀ T, UniformSmall (magnitude (flexMiss (flexChosen hh S (pick T) T) hh S T.d T.player))

def RawRemainder (pick : RawChoice P bits m q) : Prop :=
  ∀ A, UniformSmall (magnitude (rawMiss (rawChosen hh S (pick A) A) hh S A.d A.player))

def FlexBatches (pick : FlexChoice P bits m q) : Prop :=
  ∀ T, FlexFrequent hh S (pick T) T

def RawBatches (pick : RawChoice P bits m q) : Prop :=
  ∀ A, RawFrequent hh S (pick A) A

def SampledRoot (pick : RawChoice P bits m q) : Prop :=
  ∀ A, RandomBits.Unary.Root S.S S.T q S.e (chosenRoot hh S (pick A) A)

variable {hh S} {reveal : Bool}
variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm pq ph room ok

section Flex

variable {pick : FlexChoice P bits m q}
    (secure : Paper.Menu.Core S q reveal (flexCatalog hh S pick))
include secure

theorem flex_remainder_test : Target.FlexTest hh S m q ↔ FlexRemainder hh S pick := by
  have iff (T : FlexCase P bits m q) :=
    flex_iff (hh := hh) (G := flexChosen hh S (pick T) T) (C := (pick T).code)
      pm pq ph room ok (pick T).poly (pick T).time (flexChosen_deep hh S (pick T) T)
      T.fast T.before (Checks.of_core secure T)
  constructor
  · exact fun all T ↦ (iff T).mp (all T.d T.player T.fast T.before)
  intro rest d σ T fast before
  let a : FlexCase P bits m q := ⟨σ,d,T,fast,before⟩
  exact (iff a).mpr (rest a)

theorem flex_batches_test (batches : FlexBatches hh S pick) : Target.FlexTest hh S m q :=
  (flex_remainder_test pm pq ph room ok secure).mpr fun T ↦ (batches T).small pm pq ph room

include small

theorem flex_remainder : FlexAll hh S m q ↔ FlexRemainder hh S pick :=
  (Target.flex_all pm ok.bits pq ph (fun z ↦ (room z).le) small).trans
    (flex_remainder_test pm pq ph room ok secure)

theorem flex_batches (batches : FlexBatches hh S pick) : FlexAll hh S m q :=
  (flex_remainder pm pq ph room ok small secure).mpr fun T ↦ (batches T).small pm pq ph room

omit secure in
theorem flex_batches_wire {B : Paper.Wire S} (cheap : B.Fast)
    (test : B.Secure q reveal (flexCatalog hh S pick))
    (batches : FlexBatches hh S pick) : FlexAll hh S m q :=
  flex_batches pm pq ph room ok small (test.core ok pq cheap) batches

end Flex

section Raw

variable {pick : RawChoice P bits m q}
    (secure : Paper.Menu.Core S q reveal (rawCatalog hh S pick)) (out : SampledRoot hh S pick)
include secure out

theorem raw_remainder_test : Target.RawTest hh S m q ↔ RawRemainder hh S pick := by
  have iff (A : RawCase P bits m q) :=
    raw_iff (hh := hh) (G := rawChosen hh S (pick A) A) (C := (pick A).code)
      pm pq ph room ok (pick A).poly (pick A).time (rawChosen_deep hh S (pick A) A)
      A.fast A.before (Checks.of_core secure A) (out A)
  constructor
  · exact fun all A ↦ (iff A).mp (all A.d A.player A.fast A.before)
  intro rest d σ A fast before
  let a : RawCase P bits m q := ⟨σ,d,A,fast,before⟩
  exact (iff a).mpr (rest a)

theorem raw_batches_test (batches : RawBatches hh S pick) : Target.RawTest hh S m q :=
  (raw_remainder_test pm pq ph room ok secure out).mpr fun A ↦ (batches A).small pm pq ph room

include small

theorem raw_remainder : RawAll hh S m q ↔ RawRemainder hh S pick :=
  (Target.raw_all pm ok.bits pq ph (fun z ↦ (room z).le) small).trans
    (raw_remainder_test pm pq ph room ok secure out)

theorem raw_batches (batches : RawBatches hh S pick) : RawAll hh S m q :=
  (raw_remainder pm pq ph room ok small secure out).mpr fun A ↦ (batches A).small pm pq ph room

omit secure in
theorem raw_batches_wire {B : Paper.Wire S} (cheap : B.Fast)
    (test : B.Secure q reveal (rawCatalog hh S pick))
    (batches : RawBatches hh S pick) : RawAll hh S m q :=
  raw_batches pm pq ph room ok small (test.core ok pq cheap) out batches

end Raw

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
