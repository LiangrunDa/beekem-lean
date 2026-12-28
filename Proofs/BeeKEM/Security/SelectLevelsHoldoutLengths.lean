module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open TracePlan (Contains)
open Evidence (Stronger gather)
open Interleave (advice encode_eq)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N L : Nat}

open Empirical (either measurable_either)
variable {J H : Type} [Fintype J] [Fintype H] [Fintype I]
    {hit : I → X → Prop} {decode : Finset I → I}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ≥0∞} (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

open SharedSample (compatible compatible_iff every_mass Rare)

open Concentration (both)
open SharedSample (Relative Separated)

variable {M a b z : Nat}

def Rate (M L b N r : Nat) :=
  0 < N ∧ ((M ≤ N ∧ r ≤ b) ∨ ∃ e, N ≤ e*(N-L) ∧ (r+2)*e ≤ b)

def Lengths (μ : Measure Ω) (v : Bool → Ω → X) (n : Nat) (p : X → Prop)
    (hit : I → X → Prop) (M L z a b : Nat) :=
  ∀ N r, Rate M L b N r → Separated μ v n p hit N z a r

omit [Fintype I] in
theorem shorten (le : r ≤ b) (W : Concentration.Weights X)
    (yes : Relative W p hit z a b) : Relative W p hit z a r := by
  rcases yes with off|⟨large,good,small⟩
  · exact .inl off
  refine .inr ⟨large,good,fun i ↦ le_trans ?_ (small i)⟩
  have one : (1 : ℝ≥0∞) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_right₀ one le) _) _

theorem lengths (comp : Compresses hit decode L) (size : Fintype.card I ≤ 2^M)
    (yes : Relative (both μ v meas n) p hit z a b) :
    Lengths μ v n p hit M L z a b := by
  rintro N r ⟨pos,⟨many,le⟩|⟨e,room,le⟩⟩
  · exact SharedSample.separated_of_relative meas
      (size.trans (Nat.pow_le_pow_right (by decide) many)) pos (shorten le _ yes)
  exact separated meas comp pos room (shorten le _ yes)

theorem Rate.either (pos : 0 < N) (long : min M (2*L) ≤ N) (b : Nat) :
    Rate M L ((b+2)*2) N b := by
  refine ⟨pos,?_⟩
  rcases min_le_iff.mp long with left|right
  · exact .inl ⟨left,by omega⟩
  exact .inr ⟨2,by omega,le_rfl⟩

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem Lengths.short (yes : Lengths μ v n p hit M L z a ((b+2)*2))
    (pos : 0 < N) (long : min M (2*L) ≤ N) : Separated μ v n p hit N z a b :=
  yes N b (Rate.either pos long b)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout
