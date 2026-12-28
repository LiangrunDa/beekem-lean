module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactPilotRate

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
open scoped ENNReal

variable {m q n : Nat} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Trace m) (H : Coord m q → Bool) (k : Nat)

theorem tryout_scale_of_le [IsProbabilityMeasure μ] [Countable Ω] [MeasurableSingletonClass Ω]
    (n : Nat) {C D : Nat} (up : C ≤ D) :
    tryout μ X q k n D ≤ ((n+1 : Nat) : ℝ) * audit μ X H k C := by
  refine (tryout_scale μ X H k n D).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [audit,audit,expectation,expectation]
  apply add_le_add_left
  refine integral_mono (chance_integrable μ X H k D) (chance_integrable μ X H k C) ?_
  intro x
  dsimp only [chance]
  split
  · exact pow_le_pow_of_le_one (sub_nonneg.mpr (degree_le μ X H k (X x)))
      (sub_le_self _ (show 0 ≤ degree μ X H k (X x) from measureReal_nonneg)) up
  exact le_rfl

open Neighborhood (Coord)

variable {P : Nat → Suite} {bits m q B h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q) (H : Masks m q)

noncomputable def risk (i d : Nat) : Amount :=
  Randomize.avg (Private.count r) fun j ↦ Cap.amount q fun z k ↦
    tryout (draw (S z) (bits z) (m z) (q z) (h z)) (reader hh K e f A z k j) (q z) k
      (probes (m z) (q z) d z) (budget i z)

def Pilot : Prop :=
  ∃ i, ∀ d, UniformSmall (magnitude (risk hh K e S f r A i d))

noncomputable def optimum (i : Nat) : Masks m q :=
  fun z k j ↦ benchmark (draw (S z) (bits z) (m z) (q z) (h z))
    (reader hh K e f A z k j) k (q z) (budget i z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f r A H} (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1))

theorem Pilot.samples (pilot : Pilot hh K e S f r A) : Samples hh K e S f r A := by
  obtain ⟨i,small⟩ := pilot
  refine ⟨optimum hh K e S f A i,budget i,budget_poly i,UniformSmall.iff_accuracy.mpr ?_⟩
  intro d
  refine (((small d).accuracy (d+1)).add (inverse d)).mono ?_
  intro z k _
  let a := cap (q z+1) k
  have nn : 0 ≤ fee hh K e S f r A (optimum hh K e S f A i) (budget i) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ audit_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  have le := Common.Sample.mean_le (fun j : Fin (Private.count r z) ↦
    rate (draw (S z) (bits z) (m z) (q z) (h z)) (reader hh K e f A z a j.val)
      a (q z) (budget i z) d z)
  rw [Common.Sample.mean_add,mean_const (Private.positive r z)] at le
  simp only [magnitude]
  rw [abs_of_nonneg nn]
  exact (ENNReal.ofReal_le_ofReal le).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl))

include pm pq

theorem Samples.pilot (samples : Samples hh K e S f r A) : Pilot hh K e S f r A := by
  obtain ⟨U,C,pC,small⟩ := samples
  obtain ⟨i,up⟩ := dominates pC
  refine ⟨i,fun d ↦ ?_⟩
  apply (small.mul_poly ((probes_poly pm pq d).add (PolyBound.const 1))).mono
  intro z k _
  have nn : 0 ≤ risk hh K e S f r A i d z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  have le : risk hh K e S f r A i d z k ≤
      ((probes (m z) (q z) d z+1 : Nat) : ℝ) * fee hh K e S f r A U C z k := by
    unfold risk fee Randomize.avg
    rw [← mean_scale]
    apply Common.Sample.mean_le
    intro j
    let a := cap (q z+1) k
    exact tryout_scale_of_le (draw (S z) (bits z) (m z) (q z) (h z))
      (reader hh K e f A z a j.val) (U z a j.val) a _ (up z)
  simp only [magnitude]
  rw [abs_of_nonneg nn,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
    (Nat.cast_nonneg _)))

theorem pilot_iff : Pilot hh K e S f r A ↔ Criterion hh K e S f r A :=
  ⟨fun ok ↦ samples_iff.mp ok.samples,fun ok ↦ (samples_iff.mpr ok).pilot pm pq⟩

include lim in
theorem Pilot.rareWindow (ok : Pilot hh K e S f r A) :
    RareWindow hh K e S f r A :=
  ok.samples.rareWindow pm pq lim

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
