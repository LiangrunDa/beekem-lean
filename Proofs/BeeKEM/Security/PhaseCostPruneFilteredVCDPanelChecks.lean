module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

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

section Rates

variable {U : Nat → Type} {V : Nat → Nat → Type}
    [∀ z, Fintype (U z)] [∀ d z, Fintype (V d z)]
    {q : Nat → Nat} {E : ∀ z, Nat → U z → Bool}
    {G : ∀ d z, Nat → V d z → Bool}

theorem approximate (pu : ∀ z, 0 < Fintype.card (U z)) (pv : ∀ d z, 0 < Fintype.card (V d z))
    (small : ∀ d, Risk.SmallCount q (G d))
    (le : ∀ d z k, 1 ≤ k → k ≤ q z+2 →
      Tally.portion (E z k) ≤ Tally.portion (G d z k) + 1/(2:ℝ)^(z+1) + 1/(scale d z:ℝ)) :
    Risk.SmallCount q E := by
  apply (Risk.count_iff E pu).mp
  apply UniformSmall.iff_accuracy.mpr
  intro d
  have fee := ((Risk.count_iff _ (pv d)).mpr (small d)).accuracy (d+2)
  refine ((fee.add (BatchFit.tail.accuracy _)).add (inverse d)).mono ?_
  intro z k hk
  let a := cap (q z+1) k
  have zero : 0 ≤ Tally.portion (E z a) := by unfold Tally.portion; positivity
  rw [magnitude,Cap.amount,abs_of_nonneg zero]
  refine (ENNReal.ofReal_le_ofReal (le d z a (cap_pos _ hk) (cap_le _ _))).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem scaled {T : Nat → Type} [∀ z, Fintype (T z)] {F : ∀ z, Nat → T z → Bool}
    (pu : ∀ z, 0 < Fintype.card (U z)) (pt : ∀ z, 0 < Fintype.card (T z))
    {p : Nat → Nat} (poly : PolyBound p)
    (small : Risk.SmallCount q E)
    (le : ∀ z k, 1 ≤ k → k ≤ q z+2 → Tally.portion (F z k) ≤ p z * Tally.portion (E z k)) :
    Risk.SmallCount q F := by
  apply (Risk.count_iff F pt).mp
  apply (((Risk.count_iff E pu).mpr small).mul_poly poly).mono
  intro z k hk
  let a := cap (q z+1) k
  have zero : 0 ≤ Tally.portion (F z a) := by unfold Tally.portion; positivity
  simp only [magnitude,Cap.amount]
  rw [abs_of_nonneg zero,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le z a (cap_pos _ hk) (cap_le _ _)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))

end Rates

variable {bits m q w B r : Nat → Nat} {Y : Pairs bits m q w}

def draws (m q B : Nat → Nat) (d : Nat) :=
  trials m q (fun z ↦ columns (B z)) (fun _ ↦ 1) d

theorem draws_poly (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) (d : Nat) :
    PolyBound (draws m q B d) :=
  trials_poly pm pq ((PolyBound.const 2).mul ((pB.add (PolyBound.const 1)).add
    (PolyBound.const 1))) (PolyBound.const 1) d

abbrev Tickets (bits m q w B : Nat → Nat) (d z : Nat) :=
  Fin ((widthOf bits q w z) ^ draws m q B d z)

noncomputable def reject (B : Nat → Nat) (d : Nat) (Y : Pairs bits m q w)
    (z k : Nat) : Tickets bits m q w B d z → Bool :=
  bad (q z) k (B z) (logs Y z k) (draws m q B d z)

def Checks (m q : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ B, PolyBound B ∧ ∀ d, Risk.SmallCount q (reject B d Y)

noncomputable def prune (B : Nat → Nat) (Y : Pairs bits m q w) : Flags bits q w :=
  fun z k ↦ drop k (logs Y z k) (best (q z) k (B z) (logs Y z k))

theorem prune_good (B : Nat → Nat) (Y : Pairs bits m q w) (z k : Nat) :
    let xs := Ideal.pool (Y z k) (prune B Y z k)
    Clear (q z) k xs ∧ sparse (observation (m z) (q z)) k xs (Ideal.groups (B z)) := by
  intro xs
  have ok : Profiles (observation (m z) (q z)) k (B z+1) xs := by
    apply closed (D := best (q z) k (B z) (logs Y z k))
    rintro _ ⟨i,eno,rfl⟩
    exact (drop_iff (i := i) (Y := logs Y z k)).mp eno
  exact ⟨ok.1,to_sparse ok⟩

theorem positive (bits q m B : Nat → Nat) (pw : ∀ z, 0 < w z) (d z : Nat) :
    0 < Fintype.card (Tickets bits m q w B d z) := by
  rw [Fintype.card_fin]
  exact Nat.pow_pos (width_pos bits q pw z)

theorem checks_iff (pm : PolyBound m) (pq : PolyBound q) (pw : ∀ z, 0 < w z) :
    Checks m q Y ↔ Scope m q Y := by
  constructor
  · rintro ⟨B,pB,small⟩
    have p := pB.add (PolyBound.const 1)
    refine ⟨_,p.add p,prune B Y,?_,fun z k _ _ ↦ prune_good B Y z k⟩
    exact approximate (Ordinary.positive bits q pw) (positive bits q m B pw)
      small (fun d z k _ _ ↦ deletion_le (width_pos bits q pw z) (scale_pos d z)
        (q z) k (B z) (z+1) (logs Y z k))
  rintro ⟨B,pB,E,small,ok⟩
  refine ⟨B,pB,fun d ↦ scaled (Ordinary.positive bits q pw) (positive bits q m B pw d)
    (draws_poly pm pq pB d) small ?_⟩
  intro z k hk up
  exact bad_le (width_pos bits q pw z) (draws m q B d z) (ok z k hk up).1 (ok z k hk up).2

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
