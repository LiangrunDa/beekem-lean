module

public import Proofs.BeeKEM.Security.PhaseLearningBatchMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Diagonal

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "τ" => Joint.run k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

open Joint (Pair)
variable (C : Plan m q B W) (Y : Fin w → Pair m)

def Works (t : Nat) (good : Set (Pair m)) : Prop :=
  ∀ v : Fin t → Pair m, (∀ i, v i ∈ good) → (data C k v).check k = true

def AtSize (t : Nat) (b : ℝ) : Prop :=
  ∃ good, Works k C t good ∧ (ν).real {ω | τ ω ∉ good} ≤ b

variable {k G f A S Y C} {b : ℝ}

theorem AtSize.penalty_le (ok : AtSize k G f A S C t b) (pw : 0 < w)
    (lawful : Matched ν τ Y) : penalty k C Y t ≤ t * b := by
  classical
  obtain ⟨good,fits,price⟩ := ok
  let E := goodᶜ
  have le : (ν).real (τ ⁻¹' E) ≤ b := price
  rw [lawful] at le
  refine le_trans ?_ ((Teach.train_bad pw E Y t).trans
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)))
  apply Common.Sample.mean_le
  intro s
  by_cases h : Teach.spoilt E Y s
  · rw [Set.indicator_of_mem (show s ∈ {v | Teach.spoilt E Y v} from h)]
    unfold cost
    split <;> simp
  · have yes := fits (list Y s) (fun i ↦ by_contra fun no ↦ h ⟨i,no⟩)
    rw [Set.indicator_of_notMem (show s ∉ {v | Teach.spoilt E Y v} from h)]
    simp [cost,yes]

theorem AtSize.exact (ok : ∀ v : Fin t → Ω,
    (data C k (τ ∘ v)).check k = true) : AtSize k G f A S C t 0 := by
  refine ⟨Set.range τ,?_,?_⟩
  · intro v good
    choose f eq using good
    rw [show v = τ ∘ f from (funext eq).symm]
    exact ok f
  · have nil : {ω | τ ω ∉ Set.range τ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ h ⟨ω,rfl⟩
    rw [nil,measureReal_empty]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Diagonal
