module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingAgreementTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret Wide Wide.Select MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

open Lottery.AddressSampler (finite)

namespace Setup

variable {P : Nat → Suite} {bits : Nat → Nat} (A : Setup P bits)
variable (m q h : Nat → Nat)

abbrev Ticket (z : Nat) := Fin (A.T.width m q h z)

def verify (z : Nat) (i : A.Ticket m q h z) : Bool :=
  TableCheck.verify (A.e z) (A.T.draws m q h z i)

def rejects (z : Nat) : Nat :=
  (Finset.univ.filter fun i : A.Ticket m q h z ↦ A.verify m q h z i = false).card

noncomputable def rejection (z : Nat) : ℝ≥0∞ :=
  finite (A.Ticket m q h z) {i | A.verify m q h z i = false}

theorem rejection_eq (z : Nat) :
    A.rejection m q h z = (A.rejects m q h z : ℝ≥0∞) / A.T.width m q h z := by
  let bad := Finset.univ.filter fun i : A.Ticket m q h z ↦ A.verify m q h z i = false
  have eq : {i | A.verify m q h z i = false} = (bad : Set (A.Ticket m q h z)) := by
    ext i
    simp [bad]
  rw [rejection,eq,← sum_measure_singleton]
  simp only [finite,Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,div_eq_mul_inv]
  rfl

private theorem all_of_finite {d : Nat} {R : Fin d → Prop} (ok : ∀ᵐ i ∂finite (Fin d), R i)
    (i : Fin d) : R i := by
  by_contra no
  have le : finite (Fin d) {i} ≤ finite (Fin d) {j | ¬ R j} :=
    measure_mono (Set.singleton_subset_iff.mpr no)
  rw [ae_iff.mp ok,finite,Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)] at le
  exact (ENNReal.inv_pos.mpr (by finiteness)).not_ge le

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK]

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK] in
theorem draw_law (z : Nat) :
    MeasurePreserving (A.T.draws m q h z) (finite (A.Ticket m q h z))
      (draws (A.S z) (m z) (q z) (h z)) :=
  A.law.exact m q h A.independent z

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK] in
theorem valid (z : Nat) (i : A.Ticket m q h z) :
    Valid (A.K z) (A.T.draws m q h z i) :=
  all_of_finite ((A.draw_law m q h z).quasiMeasurePreserving.ae
    (Wide.valid (A.S z) _ _ _ (A.consistent z))) i

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK] in
theorem verified (z : Nat) (hh : 0 < h z) (room : Nat.clog 2 (q z+2) ≤ h z)
    (i : A.Ticket m q h z) (ok : A.verify m q h z i = true) :
    Agreement.Universal hh (A.K z) (A.e z) (A.T.draws m q h z i) :=
  Agreement.universal hh (A.valid m q h z i) ((TableCheck.verify_iff _ _).mp ok) room

theorem rejection_bound (z : Nat) : A.rejection m q h z ≤
    (TableCheck.size (m z) (q z) (h z) : ℝ≥0∞) * RoundTrip.actualError (A.S z) := by
  have : Countable (P z).SK := (A.e z).injective.countable
  have : Countable (P z).DK := (A.key z).injective.countable
  have le := TableCheck.failure (A.e z) (RoundTrip.marginal (A.independent z))
    (m z) (q z) (h z)
  rw [← (A.draw_law m q h z).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  exact le

theorem all_verified (z : Nat) (perfect : ∀ x, A.failure z x = false)
    (i : A.Ticket m q h z) : A.verify m q h z i = true := by
  apply all_of_finite _ i
  rw [ae_iff]
  simp only [Bool.not_eq_true]
  apply nonpos_iff_eq_zero.mp
  apply (A.rejection_bound m q h z).trans
  have le := A.actual_le_worst z
  rw [A.worst_eq,A.error_zero z perfect,mul_zero] at le
  rw [nonpos_iff_eq_zero.mp le,mul_zero]

theorem perfect_run (z : Nat) (hh : 0 < h z) (room : Nat.clog 2 (q z+2) ≤ h z)
    (perfect : ∀ x, A.failure z x = false) (i : A.Ticket m q h z) :
    Agreement.Universal hh (A.K z) (A.e z) (A.T.draws m q h z i) :=
  A.verified m q h z hh room i (A.all_verified m q h z perfect i)

end Setup

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
