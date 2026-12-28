module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPairedPrivate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired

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

open Panel

variable {bits m q w r : Nat → Nat}

theorem length_ratio (pm : PolyBound m) (pq : PolyBound q) (i d : Nat) :
    ∃ l, ∀ z ≥ l, length m q i d z ≤ budget i z * (2 * Diagonal.overhead m q d z) := by
  obtain ⟨l,up⟩ := Diagonal.length_ratio pm pq i d
  refine ⟨l,fun z hz ↦ ?_⟩
  have pos : 0 < Training.count m q i d z :=
    Peel.positive m q (fun _ ↦ 1) (VCD.positive i) d z
  have twice : length m q i d z ≤ 2 * Diagonal.length m q i d z := by
    unfold length Diagonal.length BatchFit.trials Teach.capacity
    rw [mul_left_comm (2:Nat),Nat.mul_add 2,← Nat.mul_assoc 2]
    have grow : Training.count m q i d z + 1 ≤ 2 * Training.count m q i d z := by omega
    exact Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right _ grow) (Nat.le_mul_of_pos_left _ (by decide : (0:Nat) < 2)))
  exact twice.trans ((Nat.mul_le_mul_left _ (up z hz)).trans_eq (by ac_rfl))

def size (Y : Pairs bits m q w) (z k : Nat) {t : Nat}
    (s : Fin (widthOf bits q w z ^ t)) :=
  Panel.width (q z) k (batch (q z) k (list (Y z k) s))

noncomputable def statistic (r : Nat → Nat) (Y : Nat → Pairs bits m q w) (t : Nat → Nat) :
    Amount :=
  Randomize.avg (Private.count r) fun j ↦ Cap.amount q fun z k ↦
    mean (fun s ↦ (size (Y j) z k (t := t z) s : ℝ))

def Sublinear (r : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∃ (a : Nat) (p : Nat → Nat), PolyBound p ∧ ∀ t, PolyBound t →
    ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k →
      (statistic r Y t z k)^(a+1) ≤ (p z:ℝ)*(t z:ℝ)^a

def Scaled (r : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∀ d, ∃ i l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k →
    (z:ℝ)^(d+2) * (2 * statistic r Y (length m q i d) z k) ≤ budget i z

theorem markov (Y : Nat → Pairs bits m q w) (i d z k : Nat) :
    budget i z * average r Y i d z k ≤ 2 * statistic r Y (length m q i d) z k := by
  unfold average statistic Randomize.avg
  rw [← mean_scale,← mean_scale]
  apply Common.Sample.mean_le
  intro j
  simp only [price,Cap.amount,Panel.mean_iff]
  rw [← mean_scale,← mean_scale]
  apply Common.Sample.mean_le
  intro s
  by_cases hit : report (Y j.val) i d z (cap (q z+1) k) s = true
  · rw [Set.indicator_of_mem (show s ∈ {s | report (Y j.val) i d z (cap (q z+1) k) s = true} from hit),mul_one]
    have up : budget i z ≤ 2 * size (Y j.val) z (cap (q z+1) k) s := of_decide_eq_true hit
    exact_mod_cast up
  rw [Set.indicator_of_notMem (show s ∉ {s | report (Y j.val) i d z (cap (q z+1) k) s = true}
    from hit),mul_zero]
  positivity

variable {Y : Nat → Pairs bits m q w}

theorem Sublinear.scaled (pm : PolyBound m) (pq : PolyBound q)
    (ok : Sublinear r Y) : Scaled r Y := by
  obtain ⟨a,p,pp,small⟩ := ok
  intro d
  obtain ⟨i,large⟩ := dominates ((Diagonal.payment_poly pm pq pp a d).mul
    (PolyBound.const (2^a)))
  obtain ⟨l,up⟩ := length_ratio pm pq i d
  obtain ⟨u,low⟩ := small _ (length_poly pm pq i d)
  refine ⟨i,max l u,fun z hz k hk ↦ ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hz
  apply Diagonal.absorb (low z hi k hk) (up z lo)
  rw [mul_pow 2 (Diagonal.overhead m q d z), mul_comm ((2:Nat)^a),← mul_assoc]
  exact large z

theorem Scaled.adequate (ok : Scaled r Y) : Adequate r Y := by
  intro d
  obtain ⟨i,l,small⟩ := ok d
  refine ⟨i,l,fun z hz k hk ↦ ?_⟩
  have nn : 0 ≤ average r Y i d z k := by rw [joint_eq,Tally.portion]; positivity
  rw [magnitude,abs_of_nonneg nn,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  have pos : 0 < budget i z := by unfold budget; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (budget i z:ℝ) from by exact_mod_cast pos)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (markov Y i d z k) (by positivity)).trans (small z hz k hk)

theorem Sublinear.counts (pm : PolyBound m) (pq : PolyBound q)
    (pw : ∀ z, 0 < w z) (ok : Sublinear r Y) : Counts r Y :=
  (counts_iff pw).mpr (ok.scaled pm pq).adequate

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired
