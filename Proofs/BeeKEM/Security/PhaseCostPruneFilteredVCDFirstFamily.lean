module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFirstBlocks

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First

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

theorem enough (m q B : Nat → Nat) (d z : Nat) :
    B z ≤ draws m q (double B) d z := by
  have h : B z ≤ columns (double B z) := by unfold columns double; omega
  have up : columns (double B z) ≤
      Teach.capacity (m z) (q z) (columns (double B z)) 1 :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact ((h.trans up).trans (Nat.le_add_right _ (z+1))).trans
    (Nat.le_mul_of_pos_left _ (scale_pos d z))

theorem reaches (m q B : Nat → Nat) {t : Nat → Nat} (pt : PolyBound t) :
    ∃ d l, ∀ z ≥ l, t z ≤ draws m q (double B) d z := by
  obtain ⟨d,l,h⟩ := pt
  refine ⟨d,max 1 l,fun z hz ↦ ?_⟩
  obtain ⟨pos,late⟩ := max_le_iff.mp hz
  have p : z^d ≤ scale d z := by
    apply (Nat.pow_le_pow_right pos (Nat.le_add_right d 1)).trans
    simp only [scale,Learning.trials,one_mul]
    omega
  exact ((h z late).trans p).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem scale_poly (d : Nat) : PolyBound (scale d) :=
  (Learning.trials_poly (PolyBound.const 1) d).add (PolyBound.const 1)

open Neighborhood (Coord)

variable {P : Nat → Suite} {bits m q B h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q)

noncomputable def perPlayer (B t : Nat → Nat) (j : Nat) : Amount :=
  Cap.amount q fun z k ↦
    excess (Contact.draw (S z) (bits z) (m z) (q z) (h z)) (Contact.reader hh K e f A z k j)
      (q z) k (B z) (t z)

noncomputable def average (B t : Nat → Nat) : Amount :=
  Randomize.avg (Private.count r) (perPlayer hh K e S f A B t)

def Bounded : Prop :=
  ∃ B, PolyBound B ∧ ∀ t, PolyBound t →
    UniformSmall (magnitude (average hh K e S f r A B t))

theorem average_nn (B t : Nat → Nat) (z k : Nat) :
    0 ≤ average hh K e S f r A B t z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ nn ..) (Nat.cast_nonneg _)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f r A} (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1))

include lim

theorem rate_eq (B d : Nat → Nat) (z k : Nat) (hk : 1 ≤ k) (le : k ≤ q z+2)
    (j : Fin (Private.count r z)) :
    fail (Contact.draw (S z) (bits z) (m z) (q z) (h z))
      (Contact.reader hh K e f A z k j.val) (q z) k (B z) (d z) =
    probability (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (S z) (f z)
      (A k j.val z) k (B z) (d z) :=
  (Contact.at_prefix (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (S z) (f z)
    (A k j.val z) k (lim z k hk le j) (d z)
    {Y | pass (q z) k (B z) Y = false}).symm

theorem larger_avg (B t : Nat → Nat) (d z k : Nat) (hk : 1 ≤ k)
    (up : t z ≤ draws m q (double B) d z) :
    average hh K e S f r A (double B) t z k ≤ t z * window hh K e S f r A B d z k := by
  unfold average window Randomize.avg
  rw [← mean_scale]
  apply Common.Sample.mean_le
  intro j
  let a := cap (q z+1) k
  have eq := rate_eq (hh := hh) (K := K) (e := e) (S := S) (f := f)
    lim B (draws m q (double B) d) z a (cap_pos _ hk) (cap_le _ _) j
  exact (larger (Contact.draw (S z) (bits z) (m z) (q z) (h z))
    (Contact.reader hh K e f A z a j.val) (q z) a (B z) up).trans_eq (congrArg _ eq)

theorem bound_avg (B M : Nat → Nat) (up : ∀ z, 4*(B z+1) ≤ M z)
    (d u z k : Nat) (hk : 1 ≤ k) :
    window hh K e S f r A M d z k ≤ 1/(scale u z : ℝ) +
      average hh K e S f r A B (fun z ↦ scale u z * draws m q (double M) d z) z k := by
  let a := cap (q z+1) k
  let t := draws m q (double M) d
  have each (j : Fin (Private.count r z)) :
      failure hh K e S f (A a j.val) M d z k ≤
        1/(scale u z : ℝ) + perPlayer hh K e S f A B (fun z ↦ scale u z * t z) j.val z k := by
    have eq := rate_eq (hh := hh) (K := K) (e := e) (S := S) (f := f)
      lim M t z a (cap_pos _ hk) (cap_le _ _) j
    exact eq.ge.trans (loss (Contact.draw (S z) (bits z) (m z) (q z) (h z))
      (Contact.reader hh K e f A z a j.val) (q z) a (scale_pos u z) (up z) (enough m q M d z))
  have le := Common.Sample.mean_le each
  rw [Common.Sample.mean_add,mean_const (Private.positive r z)] at le
  exact le

theorem of_rareWindow (test : RareWindow hh K e S f r A) :
    Bounded hh K e S f r A := by
  obtain ⟨i,small⟩ := test
  refine ⟨double (budget i),(budget_poly i).add (budget_poly i),fun t pt ↦ ?_⟩
  obtain ⟨d,l,up⟩ := reaches m q (budget i) pt
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨n,h⟩ := ((small d).mul_poly pt).accuracy a
  refine ⟨max l n,fun z hz k hk ↦ ?_⟩
  obtain ⟨late,big⟩ := max_le_iff.mp hz
  refine le_trans (mul_le_mul_right ?_ _) (h z big k hk)
  have nn := average_nn hh K e S f r A (double (budget i)) t z k
  simp only [magnitude]
  rw [abs_of_nonneg nn,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((larger_avg lim (budget i) t d z k hk (up z late)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))

include pm pq

theorem Bounded.rareWindow (ok : Bounded hh K e S f r A) : RareWindow hh K e S f r A := by
  obtain ⟨b,pb,small⟩ := ok
  obtain ⟨i,up⟩ := dominates ((PolyBound.const 4).mul (pb.add (PolyBound.const 1)))
  refine ⟨i,fun d ↦ UniformSmall.iff_accuracy.mpr ?_⟩
  intro u
  have pt := draws_poly pm pq ((budget_poly i).add (budget_poly i)) d
  have pe := small _ ((scale_poly u).mul pt)
  apply ((inverse u).add (pe.accuracy _)).mono
  intro z k hk
  simp only [magnitude]
  rw [abs_of_nonneg (Contact.nonneg _ _ _ _)]
  exact (ENNReal.ofReal_le_ofReal (bound_avg lim b (budget i) up d u z k hk)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_abs_self _))))

theorem first_iff :
    Bounded hh K e S f r A ↔ RareWindow hh K e S f r A :=
  ⟨Bounded.rareWindow pm pq lim,of_rareWindow lim⟩

theorem of_contact (rich : Contact.Criterion hh K e S f r A) :
    Bounded hh K e S f r A :=
  of_rareWindow lim (rich.rareWindow pm pq lim)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First
