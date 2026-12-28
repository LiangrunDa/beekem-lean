module

public import Proofs.BeeKEM.Security.SelectLevelsTriangle
public import Proofs.BeeKEM.Security.SelectLevelsBiasScale
public import Proofs.BeeKEM.Security.SelectLevelsRadii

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
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev RadiusChoice (R : Nat → Nat) :=
  Option {J : Nat → Nat // ∀ z, min 1 (R z) ≤ J z ∧ J z ≤ R z}

variable {R : Nat → Nat} (D : Budgeted q R) (pm : PolyBound m) (S : Setup P bits)

noncomputable def flexSweepAt (i : RadiusChoice R) (T : FlexCase P bits m q) : Paper.Menu P :=
  match i with
  | none => flexWallet (.cuts pm D.queries 0) (Varying.positive q) S T
  | some j => flexBias (D.restrict j.val j.property) S T

noncomputable def flexSweep (a : RadiusChoice R × FlexCase P bits m q) : Paper.Menu P :=
  flexSweepAt D pm S a.1 a.2

noncomputable def rawSweepAt (i : RadiusChoice R) (A : RawCase P bits m q) : Paper.Menu P :=
  match i with
  | none => rawWallet (.cuts pm D.queries 0) (Varying.positive q) S A
  | some j => rawBias (D.restrict j.val j.property) S A

noncomputable def rawSweep (a : RadiusChoice R × RawCase P bits m q) : Paper.Menu P :=
  rawSweepAt D pm S a.1 a.2

noncomputable def sweepRoot (i : RadiusChoice R) (A : RawCase P bits m q) :
    RandomBits.OutputClass P bits :=
  match i with
  | none => walletRoot (.cuts pm D.queries 0) (Varying.positive q) S A
  | some j => biasRoot (D.restrict j.val j.property) S A

variable {S} {reveal : Bool}

theorem flex_sweep_iff :
    Paper.Menu.Core S q reveal (flexSweep D pm S) ↔
    ∀ i, Paper.Menu.Core S q reveal (flexSweepAt D pm S i) :=
  core_product (flexSweepAt D pm S)

theorem raw_sweep_iff :
    Paper.Menu.Core S q reveal (rawSweep D pm S) ↔
    ∀ i, Paper.Menu.Core S q reveal (rawSweepAt D pm S i) :=
  core_product (rawSweepAt D pm S)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
