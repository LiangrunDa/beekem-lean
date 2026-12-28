module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Concentration
open Replay.Mixed (Seed encode)

variable {Ω : Type} {k B L t : Nat} {i : Slot q} {hh : 0 < h}
    {v : Bool → Ω → Transcript (User m)} {p : Transcript (User m) → Prop}

variable {W : Weights (Transcript (User m))} {R : Nat → Nat → ℝ}

def Calibrated (W : Weights (Transcript (User m))) (k h : Nat) (i : Slot q)
    (p : Transcript (User m) → Prop) (R : Nat → Nat → ℝ) :=
  ∀ B L : Nat,
    (1/2 < R B L → ∃ D : Book m q h L, (B : ℝ≥0∞) * W.value (missed k i p D) ≤ 1) ∧
    (∀ D : Book m q h L, (32:ℝ≥0∞) * B * W.value (missed k i p D) ≤ 1 → 3/4 ≤ R B L)

theorem calibrated [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (meas : ∀ b (u : Transcript (User m) → Prop), MeasurableSet {w | u (v b w)})
    (n : Nat) (ok : Legal hh k i p) :
    Calibrated (both μ v meas n) k h i p (rate μ v n k h i p) :=
  fun _ _ ↦ ⟨sampling meas ok,training meas ok⟩

theorem best_exists (W : Weights (Transcript (User m))) (k h : Nat) (i : Slot q)
    (p : Transcript (User m) → Prop) (L : Nat) :
    ∃ C : Book m q h L, ∀ D : Book m q h L, W.value (missed k i p C) ≤ W.value (missed k i p D) := by
  obtain ⟨C,_,le⟩ := exists_min_image univ (fun C : Book m q h L ↦ W.value (missed k i p C))
    univ_nonempty
  exact ⟨C,fun D ↦ le D (mem_univ _)⟩

noncomputable def best (W : Weights (Transcript (User m))) (k h : Nat) (i : Slot q)
    (p : Transcript (User m) → Prop) (L : Nat) := (best_exists W k h i p L).choose

theorem Calibrated.sound (ok : Calibrated W k h i p R) (high : 1/2 < R B L) :
    (B : ℝ≥0∞) * W.value (missed k i p (best W k h i p L)) ≤ 1 := by
  obtain ⟨D,small⟩ := (ok B L).1 high
  exact (mul_le_mul' le_rfl ((best_exists W k h i p L).choose_spec D)).trans small

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
