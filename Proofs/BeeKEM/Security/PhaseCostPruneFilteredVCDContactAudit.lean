module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactMoment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Neighborhood (Coord)

variable {P : Nat → Suite} {bits m q B h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q) (H : Masks m q)

noncomputable def fee (C : Nat → Nat) : Amount :=
  Randomize.avg (Private.count r) fun j ↦ Cap.amount q fun z k ↦
    audit (draw (S z) (bits z) (m z) (q z) (h z)) (reader hh K e f A z k j)
      (H z k j) k (C z)

def Moment : Prop :=
  ∃ C, PolyBound C ∧ UniformSmall (magnitude (fee hh K e S f r A H C))

def Samples : Prop := ∃ H, Moment hh K e S f r A H

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f r A H} (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1))

theorem moment_iff : Moment hh K e S f r A H ↔ Heavy hh K e S f r A H := by
  constructor
  · rintro ⟨C,pC,small⟩
    refine ⟨_,(PolyBound.const 2).mul pC,(small.mul_poly (PolyBound.const 2)).mono ?_⟩
    intro z k _
    have nn : 0 ≤ cost hh K e S f r A H (fun z ↦ 2*C z) z k :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ nonnegative _ _ _ _ _) (Nat.cast_nonneg _)
    have le : cost hh K e S f r A H (fun z ↦ 2*C z) z k ≤ 2 * fee hh K e S f r A H C z k := by
      unfold cost fee Randomize.avg
      rw [← mean_scale]
      apply Common.Sample.mean_le
      intro j
      let a := cap (q z+1) k
      exact penalty_le (draw (S z) (bits z) (m z) (q z) (h z)) (reader hh K e f A z a j.val)
        (H z a j.val) a (C z)
    simp only [magnitude]
    rw [abs_of_nonneg nn,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    push_cast
    exact ENNReal.ofReal_le_ofReal (le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
  rintro ⟨b,pb,small⟩
  have lin : PolyBound (fun z ↦ z) := ⟨1,0,fun z _ ↦ (pow_one z).symm.le⟩
  refine ⟨_,pb.mul (lin.add (PolyBound.const 1)),(small.add BatchFit.tail).mono ?_⟩
  intro z k _
  have nn : 0 ≤ fee hh K e S f r A H (fun z ↦ b z*(z+1)) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ audit_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  let a := cap (q z+1) k
  have le := Common.Sample.mean_le (fun j : Fin (Private.count r z) ↦
    audit_le (draw (S z) (bits z) (m z) (q z) (h z)) (reader hh K e f A z a j.val)
      (H z a j.val) a (b z) z)
  rw [Common.Sample.mean_add,mean_const (Private.positive r z)] at le
  simp only [magnitude]
  rw [abs_of_nonneg nn]
  exact (ENNReal.ofReal_le_ofReal le).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl))

theorem samples_iff : Samples hh K e S f r A ↔ Criterion hh K e S f r A := by
  simp only [Samples,Criterion,moment_iff]

include pm pq lim in
theorem Samples.rareWindow (samples : Samples hh K e S f r A) :
    RareWindow hh K e S f r A :=
  (samples_iff.mp samples).rareWindow pm pq lim

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
