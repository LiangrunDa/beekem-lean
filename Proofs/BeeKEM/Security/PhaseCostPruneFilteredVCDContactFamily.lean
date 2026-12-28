module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactSource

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

abbrev Masks (m q : Nat → Nat) := ∀ z, Nat → Nat → Coord (m z) (q z) → Bool

variable {P : Nat → Suite} {bits m q B h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q) (H : Masks m q)

def reader (z k j : Nat) :=
  record (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A k j z) k

noncomputable def cost (B : Nat → Nat) : Amount :=
  Randomize.avg (Private.count r) fun j ↦ Cap.amount q fun z k ↦
    penalty (draw (S z) (bits z) (m z) (q z) (h z)) (reader hh K e f A z k j)
      (H z k j) k (B z)

def Heavy : Prop :=
  ∃ B, PolyBound B ∧ UniformSmall (magnitude (cost hh K e S f r A H B))

def Criterion : Prop := ∃ H, Heavy hh K e S f r A H

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f r A H} (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1))

include lim in
theorem bound (H : Masks m q) (M : Nat → Nat) (up : ∀ z, B z+B z ≤ M z)
    (d z k : Nat) (hk : 1 ≤ k) :
    window hh K e S f r A M d z k ≤
      factor (draws m q (double M) d z) * cost hh K e S f r A H B z k := by
  let a := cap (q z+1) k
  unfold cost Randomize.avg
  rw [← mean_scale]
  apply Common.Sample.mean_le
  intro j
  exact probability_le (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (S z) (f z) (A a j.val z) a (lim z a (cap_pos _ hk) (cap_le _ _) j)
    (H z a j.val) _ (up z)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem nonneg (B : Nat → Nat) (d z k : Nat) : 0 ≤ window hh K e S f r A B d z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

include pm pq lim

theorem Heavy.rareWindow (rich : Heavy hh K e S f r A H) : RareWindow hh K e S f r A := by
  obtain ⟨b,pb,small⟩ := rich
  obtain ⟨i,up⟩ := dominates (pb.add pb)
  refine ⟨i,fun d ↦ ?_⟩
  have pt := draws_poly pm pq ((budget_poly i).add (budget_poly i)) d
  apply (small.mul_poly (factor_poly pt)).mono
  intro z k hk
  simp only [magnitude]
  rw [abs_of_nonneg (nonneg _ _ _ _),← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((bound (B := b) lim H (budget i) up d z k hk).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))

theorem Criterion.rareWindow (rich : Criterion hh K e S f r A) : RareWindow hh K e S f r A := by
  obtain ⟨H,ok⟩ := rich
  exact ok.rareWindow pm pq lim

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
