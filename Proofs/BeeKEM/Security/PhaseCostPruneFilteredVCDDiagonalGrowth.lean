module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDDiagonalSize

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Diagonal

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

variable {P : Nat → Suite} {bits m q w h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q)

def Scaled : Prop :=
  ∀ d, ∃ i l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k →
    (z:ℝ)^(d+2) * (2 * statistic hh K e S f r A (length m q i d) z k) ≤ budget i z

variable {hh K e S f r A}

theorem of_first (ok : First.Bounded hh K e S f r A) : Sublinear hh K e S f r A := by
  obtain ⟨B,pB,test⟩ := ok
  refine ⟨0,fun z ↦ B z+1,pB.add (PolyBound.const 1),fun t pt ↦ ?_⟩
  obtain ⟨l,H⟩ := (test t pt).accuracy 0
  refine ⟨l,fun z hz k hk ↦ ?_⟩
  have h := H z hz k hk
  rw [pow_zero,one_mul,magnitude,ENNReal.ofReal_le_one] at h
  simp only [zero_add,pow_one,pow_zero,mul_one,Nat.cast_add,Nat.cast_one]
  have each (j : Fin (Private.count r z)) :
      perTape hh K e S f A t j.val z k ≤
        (B z:ℝ) + First.perPlayer hh K e S f A B t j.val z k := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  have le := Common.Sample.mean_le each
  rw [Common.Sample.mean_add,mean_const (Private.positive r z)] at le
  exact le.trans (add_le_add le_rfl ((le_abs_self _).trans h))

theorem Sublinear.scaled (pm : PolyBound m) (pq : PolyBound q)
    (ok : Sublinear hh K e S f r A) : Scaled hh K e S f r A := by
  obtain ⟨a,p,pp,small⟩ := ok
  intro d
  obtain ⟨i,large⟩ := dominates (payment_poly pm pq pp a d)
  obtain ⟨l,up⟩ := length_ratio pm pq i d
  obtain ⟨u,low⟩ := small _ (length_poly pm pq i d)
  refine ⟨i,max l u,fun z hz k hk ↦ ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hz
  exact absorb (low z hi k hk) (up z lo) (large z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem of_rareWindow
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1))
    (ok : RareWindow hh K e S f r A) : Sublinear hh K e S f r A :=
  of_first (First.of_rareWindow lim ok)

theorem Scaled.adequate (ok : Scaled hh K e S f r A) :
    Adequate hh K e S f r A := by
  intro d
  obtain ⟨i,l,small⟩ := ok d
  refine ⟨i,l,fun z hz k hk ↦ ?_⟩
  rw [magnitude,abs_of_nonneg (miss_nn ..),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  have pos : 0 < budget i z := by unfold budget; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (budget i z:ℝ) from by exact_mod_cast pos)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (markov_avg i d z k) (by positivity)).trans (small z hz k hk)

theorem Sublinear.adequate (pm : PolyBound m) (pq : PolyBound q)
    (ok : Sublinear hh K e S f r A) : Adequate hh K e S f r A :=
  (ok.scaled pm pq).adequate

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Diagonal
