module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDDiagonalFamily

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

open Many.Meter (pow_poly)

variable {m q p : Nat → Nat}

def overhead (m q : Nat → Nat) (d z : Nat) :=
  scale d z * (2 * (2*(z+1)+3) * (m z+1+(q z+1)) + (z+1))

theorem overhead_poly (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (overhead m q d) := by
  have z : PolyBound (fun z ↦ z) := ⟨1,0,by simp⟩
  have s := z.add (PolyBound.const 1)
  have b := ((PolyBound.const 2).mul s).add (PolyBound.const 3)
  exact (First.scale_poly d).mul ((((PolyBound.const 2).mul b).mul
    ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1)))).add s)

theorem binary (pp : PolyBound p) :
    ∃ l, ∀ z ≥ l, Nat.clog 2 (p z) ≤ z+1 := by
  obtain ⟨l,H⟩ := (BatchFit.tail.mul_poly pp).accuracy 0
  refine ⟨l,fun z hz ↦ (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr ?_⟩
  have h := H z hz 1 le_rfl
  simp only [pow_zero,one_mul] at h
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_one,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem length_ratio (pm : PolyBound m) (pq : PolyBound q) (i d : Nat) :
    ∃ l, ∀ z ≥ l, length m q i d z ≤ budget i z * overhead m q d z := by
  obtain ⟨l,pass⟩ := binary ((BatchFit.trials_poly pm pq (rates_poly i)
    (PolyBound.const 1) d).mul (PolyBound.const 2))
  refine ⟨l,fun z hz ↦ ?_⟩
  have le : Peel.passes m q (rates i) (fun _ ↦ 1) d z ≤ 2*(z+1)+3 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (pass z hz)) _
  have pos : 0 < budget i z := by unfold budget; positivity
  calc
    _ ≤ scale d z * (rates i z * (2*(z+1)+3) * (m z+1+(q z+1)*1) +
          budget i z * (z+1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
        (Nat.le_mul_of_pos_left _ pos))
    _ = _ := by unfold rates overhead; ring

def payment (m q p : Nat → Nat) (a d z : Nat) :=
  (z^(d+2)*2)^(a+1) * p z * (overhead m q d z)^a

theorem payment_poly (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) (a d : Nat) : PolyBound (payment m q p a d) := by
  have z : PolyBound (fun z ↦ z) := ⟨1,0,by simp⟩
  exact ((pow_poly ((pow_poly z (d+2)).mul (PolyBound.const 2)) (a+1)).mul pp).mul
    (pow_poly (overhead_poly pm pq d) a)

theorem absorb {x : ℝ} {a z P u B t d : Nat}
    (small : x^(a+1) ≤ (P:ℝ)*(t:ℝ)^a)
    (size : t ≤ B*u) (up : (z^(d+2)*2)^(a+1)*P*u^a ≤ B) :
    (z:ℝ)^(d+2)*(2*x) ≤ B := by
  have paid : ((z:ℝ)^(d+2)*2)^(a+1)*P*(u:ℝ)^a ≤ B := by exact_mod_cast up
  have le : (t:ℝ) ≤ (B:ℝ)*u := by exact_mod_cast size
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero a) (Nat.cast_nonneg _)
  rw [← mul_assoc,mul_pow]
  calc
    _ ≤ ((z:ℝ)^(d+2)*2)^(a+1) * ((P:ℝ)*((B:ℝ)*u)^a) :=
      mul_le_mul_of_nonneg_left (small.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) le _) (by positivity))) (by positivity)
    _ = (((z:ℝ)^(d+2)*2)^(a+1)*P*(u:ℝ)^a)*(B:ℝ)^a := by rw [mul_pow]; ring
    _ ≤ (B:ℝ)*(B:ℝ)^a := mul_le_mul_of_nonneg_right paid (by positivity)
    _ = _ := (pow_succ' _ _).symm

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Diagonal
