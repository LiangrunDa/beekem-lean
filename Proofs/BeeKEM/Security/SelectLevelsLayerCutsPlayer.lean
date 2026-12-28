module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsEvents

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

open Attention (noEdit)

section
variable (T : FlexCase P bits m q)

noncomputable def flexLayerCuts (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (T : FlexCase P bits m q) (J : IntervalBudget) :=
  flexNear (EditBudget.fixed pq 0) (LayerBooks.refs pm pq J) noEdit S T

theorem flex_layer_cut_iff (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexLayerCuts pm pq S T J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (LayerBooks.paid T.d J)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered_iff pm pq room ok (EditBudget.fixed pq 0) (LayerBooks.refs pm pq J)
    noEdit T secure (LayerBooks.between pm pq J T.d) few

theorem flex_layer_cuts (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexLayerCuts pm pq S T J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (LayerBooks.safe T.d J)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_layer_cut_iff pm pq room ok T J secure
    ((LayerBooks.paid_sub J T.d).flex_on pm pq room sparse T few)).mpr
    (flex_of_on T ((LayerBooks.late_sub J T.d).flex_on pm pq room sparse T few))

theorem flex_layer_cut_counts (r : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexLayerCuts pm pq S T (LayerBooks.price pm pq r)))
    (yes : flexSupports hh S T (LayerBooks.counts T.d r)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_layer_cuts pm pq room ok T (LayerBooks.price pm pq r) secure
    ((LayerBooks.counts_sub pm pq T.d r).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

theorem flex_layer_cut_snapshots (r : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexLayerCuts pm pq S T (LayerBooks.price pm pq r)))
    (yes : flexSupports hh S T (LayerBooks.snapshots T.d r)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_layer_cuts pm pq room ok T (LayerBooks.price pm pq r) secure
    ((LayerBooks.snapshots_sub pm pq T.d r).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

theorem flex_layer_cut_local (J H : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexLayerCuts pm pq S T (LayerBooks.scale pq (LayerBooks.combine J H))))
    (yes : flexSupports hh S T (LayerBooks.variableChoice T.d J H)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_layer_cuts pm pq room ok T (LayerBooks.scale pq (LayerBooks.combine J H)) secure
    ((LayerBooks.variable_sub pq J H T.d).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

end

section
variable (A : RawCase P bits m q)

noncomputable def rawLayerCuts (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (J : IntervalBudget) :=
  rawNear (EditBudget.fixed pq 0) (LayerBooks.refs pm pq J) noEdit S A

noncomputable def layerCutRoot (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (J : IntervalBudget) :=
  nearRoot (EditBudget.fixed pq 0) (LayerBooks.refs pm pq J) noEdit S A

theorem raw_layer_cut_iff (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawLayerCuts pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (layerCutRoot pm pq S A J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (LayerBooks.paid A.d J)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered_iff pm pq room ok (EditBudget.fixed pq 0) (LayerBooks.refs pm pq J)
    noEdit A secure extra (LayerBooks.between pm pq J A.d) few

theorem raw_layer_cuts (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawLayerCuts pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (layerCutRoot pm pq S A J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (LayerBooks.safe A.d J)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_layer_cut_iff pm pq room ok A J secure extra
    ((LayerBooks.paid_sub J A.d).raw_on pm pq room sparse A few)).mpr
    (raw_of_on A ((LayerBooks.late_sub J A.d).raw_on pm pq room sparse A few))

theorem raw_layer_cut_counts (r : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawLayerCuts pm pq S A (LayerBooks.price pm pq r)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (layerCutRoot pm pq S A (LayerBooks.price pm pq r)))
    (yes : rawSupports hh S A (LayerBooks.counts A.d r)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_layer_cuts pm pq room ok A (LayerBooks.price pm pq r) secure extra
    ((LayerBooks.counts_sub pm pq A.d r).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

theorem raw_layer_cut_snapshots (r : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawLayerCuts pm pq S A (LayerBooks.price pm pq r)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (layerCutRoot pm pq S A (LayerBooks.price pm pq r)))
    (yes : rawSupports hh S A (LayerBooks.snapshots A.d r)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_layer_cuts pm pq room ok A (LayerBooks.price pm pq r) secure extra
    ((LayerBooks.snapshots_sub pm pq A.d r).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

theorem raw_layer_cut_local (J H : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawLayerCuts pm pq S A (LayerBooks.scale pq (LayerBooks.combine J H))))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (layerCutRoot pm pq S A (LayerBooks.scale pq (LayerBooks.combine J H))))
    (yes : rawSupports hh S A (LayerBooks.variableChoice A.d J H)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_layer_cuts pm pq room ok A (LayerBooks.scale pq (LayerBooks.combine J H)) secure extra
    ((LayerBooks.variable_sub pq J H A.d).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
