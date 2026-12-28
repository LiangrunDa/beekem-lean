module

public import Proofs.BeeKEM.Security.PhaseLearningTeachTrain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open HeldOut (Trace)
open Pack (Profile)
open Pack.Block (ideal)

variable {P : Suite} {m q h k n w t B : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

variable (Y : Fin w → Trace m) (V : Nat → Profile P m q h B)
local notation "μ" => draws S m q h
local notation "ν" => law μ (uniform n)
local notation "τ" => ideal k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

variable {k G f A S Y V}
    {a b c : ℝ} {pool : Set (Trace m)}
    {serve : (Fin t → Trace m) → Trace m → Prop} {D : Nat}

def reject {Y : Fin w → Trace m} (pool : Set (Trace m)) (bad : Set Ω) (s : Fin (w^t)) : Set Ω :=
  bad ∪ { _ω : Ω | spoilt poolᶜ Y s }

theorem reject_mass {bad : Set Ω} (pos : 0 < w) (lawful : Matched ν τ Y)
    (test : (ν).real bad ≤ b) (train : (ν).real (τ ⁻¹' poolᶜ) ≤ c) :
    mean (fun s : Fin (w^t) ↦ (ν).real (reject (Y := Y) pool bad s)) ≤ b + t * c := by
  classical
  let Z := {s : Fin (w^t) | spoilt poolᶜ Y s}
  let pay := Z.indicator (fun _ ↦ (1 : ℝ))
  have le (s : Fin (w^t)) : (ν).real (reject (Y := Y) pool bad s) ≤ b + pay s := by
    refine (measureReal_union_le _ _).trans (add_le_add test ?_)
    by_cases h : s ∈ Z
    · rw [show pay s = 1 from Set.indicator_of_mem h _]
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
    · have empty : { _ω : Ω | spoilt poolᶜ Y s } = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ h
      rw [empty, measureReal_empty, show pay s = 0 from Set.indicator_of_notMem h _]
  refine (Common.Sample.mean_le le).trans ?_
  rw [Common.Sample.mean_add,mean_const (Nat.pow_pos pos)]
  rw [lawful] at train
  exact add_le_add le_rfl ((train_bad pos poolᶜ Y t).trans
    (mul_le_mul_of_nonneg_left train (Nat.cast_nonneg _)))

theorem Learns.of_examples {bad : Set Ω} (pos : 0 < w) (lawful : Matched ν τ Y)
    (test : (ν).real bad ≤ b) (train : (ν).real (τ ⁻¹' poolᶜ) ≤ c)
    (limit : Limit Set.univ serve D) (cap : (D : ℝ) ≤ a)
    (real : ∀ s : Fin (w^t), (∀ j, list Y s j ∈ pool) → Guards k G f A S Y V s serve bad) :
    Learns k G f A S Y V t a (b + t * c) := by
  classical
  refine ⟨serve,D,reject (Y := Y) pool bad,limit,cap,reject_mass pos lawful test train,?_⟩
  intro s
  by_cases pass : ∀ j, list Y s j ∈ pool
  · exact (real s pass).mono fun _ h ok ↦ h (fun fail ↦ ok (Or.inl fail))
  · push Not at pass
    exact Filter.Eventually.of_forall fun _ ok ↦ False.elim (ok (Or.inr pass))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
