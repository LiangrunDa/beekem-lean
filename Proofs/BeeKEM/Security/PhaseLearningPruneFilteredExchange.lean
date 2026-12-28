module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredDifference

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}

variable {Ω : Type} (D : Data (User m) Ω P n) (g : Transform Ω n)
    (B : Ω → Wide.Player P n m) {N : Nat} (J : Partition (q+1) N)
    (U : Fin N → Ω → Common.Access m) (k : Nat)

def StageReads : Prop :=
  ∀ i r x, Reads (U i x) (segment J k i r (B x))

def Tiny : Prop := ∀ i, J.right i - J.left i ≤ 1

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def value (i : Fin N) (b : Bool) : ℝ :=
  (law μ (uniform n)).real (endpoint D g B (U i) q k (J.left i) (J.right i) b)

theorem integrate (tiny : Tiny J) (reads : StageReads B J U k) (i : Fin N) :
    (∫ r, diff (Residual.rate (possible q k) D g
      (fun x ↦ segment J k i r (B x)) k μ) ∂block (uniform n) (q+1)) =
        diff (value D g B J U k μ i) := by
  let E := endpoint D g B (U i) q k (J.left i) (J.right i)
  let a := (J.ord i).trans (J.le i)
  let F := fun (r : Fin (q+1) → Bits n) b ↦
    (law μ (uniform n)).real (attach (truncate a r) ⁻¹' E b)
  have eq (r) : diff (Residual.rate (possible q k) D g
      (fun x ↦ segment J k i r (B x)) k μ) = diff (F r) :=
    difference D g B (U i) μ q k (J.right i) (truncate a r) (J.ord i) (tiny i) (reads i r)
  have side (b) : (∫ r, F r b ∂block (uniform n) (q+1)) = value D g B J U k μ i b := by
    have meas : MeasurableSet (E b) :=
      Public.measurable_selected D g B k (fun x ↦ issue q k (J.left i) (J.right i) (U i x)) _
    refine (integral_attach_eq μ (fun _ : Fin (q+1) → Bits n ↦ E b) a (fun _ ↦ meas)).trans ?_
    change (∫ _ : Fin (q+1) → Bits n, (law μ (uniform n)).real (E b)
        ∂block (uniform n) (q+1)) = _
    rw [integral_const,probReal_univ,one_smul]
    rfl
  simp_rw [eq,diff]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,side,side]

theorem exchange (tiny : Tiny J) (reads : StageReads B J U k) :
    mean (fun d ↦ diff (Residual.rate (possible q k) D g
      (fun x ↦ stage J k d (B x)) k μ)) =
    mean (fun i ↦ diff (value D g B J U k μ i)) := by
  unfold stage
  rw [mean_ticket n N (q+1) (fun i r ↦ diff (Residual.rate (possible q k) D g
    (fun x ↦ segment J k i r (B x)) k μ))]
  simp_rw [integrate D g B J U k μ tiny reads]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
