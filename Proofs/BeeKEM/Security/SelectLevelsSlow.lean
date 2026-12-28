module

public import Proofs.BeeKEM.Security.SelectLevelsVariation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

def Growing (R : Nat → Nat) : Prop :=
  Monotone R ∧ (∀ z, R z ≤ z) ∧ ∀ n, ∃ l, ∀ z ≥ l, n ≤ R z

theorem slow_limit (f : Nat → Nat → Nat → ℝ≥0∞) (small : ∀ n, UniformSmall (f n)) :
    ∃ R, Growing R ∧ UniformSmall fun z k ↦ f (R z) z k := by
  classical
  have good := fun n ↦ (small n).accuracy n
  unfold Accuracy at good
  choose start late using good
  let R := fun z ↦ Nat.findGreatest (fun n ↦ start n ≤ z) z
  have rise : Monotone R := fun _ _ le ↦ Nat.findGreatest_mono (fun _ h ↦ le_trans h le) le
  have high (n : Nat) : ∃ l, ∀ z ≥ l, n ≤ R z := by
    refine ⟨max n (start n),fun z hz ↦ ?_⟩
    exact Nat.le_findGreatest (max_le_iff.mp hz).1 (max_le_iff.mp hz).2
  refine ⟨R,⟨rise,fun z ↦ Nat.findGreatest_le z,high⟩,UniformSmall.iff_accuracy.mpr ?_⟩
  intro d
  refine ⟨max 1 (max d (start d)),fun z hz k pos ↦ ?_⟩
  obtain ⟨one,rem⟩ := max_le_iff.mp hz
  obtain ⟨dz,st⟩ := max_le_iff.mp rem
  have le : d ≤ R z := Nat.le_findGreatest dz st
  have now : start (R z) ≤ z :=
    Nat.findGreatest_spec (P := fun n ↦ start n ≤ z) dz st
  have power : (z : ℝ≥0∞)^d ≤ (z : ℝ≥0∞)^(R z) :=
    pow_le_pow_right₀ (by exact_mod_cast one) le
  exact (mul_le_mul_left power _).trans (late (R z) z now k pos)

namespace TailClose

variable {p : Amount} {t g : Nat → Amount} (ok : TailClose q p t)
    (step : ∀ r z k, g r z k = t r z k - t (r+1) z k)

noncomputable def error (q : Nat → Nat) (p : Amount) (t : Nat → Amount) (r z k : Nat) :=
  ENNReal.ofReal |p z k - t r z (clipped q z k)|

noncomputable def mass (q : Nat → Nat) (g : Nat → Amount) (r z k : Nat) :=
  magnitude (g r) z (clipped q z k)

def Control (q : Nat → Nat) (p : Amount) (t g : Nat → Amount) (R : Nat → Nat) : Prop :=
  UniformSmall (fun z k ↦ (∑ r ∈ Finset.range (R z + 1), error q p t r z k) +
    ∑ r ∈ Finset.range (R z), mass q g r z k)

include ok step in
theorem growth : ∃ R, Growing R ∧ Control q p t g R :=
  slow_limit (fun n z k ↦ (∑ r ∈ Finset.range (n+1), error q p t r z k) +
    ∑ r ∈ Finset.range n, mass q g r z k)
    (fun n ↦ (ok.finite (n+1)).add (ok.variation step n))

variable {R : Nat → Nat}

theorem Control.select (small : Control q p t g R)
    (j : Nat → Nat → Nat) (le : ∀ z k, 1 ≤ k → j z k ≤ R z) :
    Residual.Close p (fun z k ↦ t (j z k) z (clipped q z k)) := by
  unfold Control at small
  refine small.mono fun z k pos ↦ ?_
  exact le_add_right (Finset.single_le_sum (f := fun r ↦ error q p t r z k)
    (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le (le z k pos))))

theorem Control.variation (small : Control q p t g R) :
    UniformSmall (fun z k ↦ ∑ r ∈ Finset.range (R z), mass q g r z k) := by
  unfold Control at small
  exact small.mono fun _ _ _ ↦ le_add_left le_rfl

end TailClose

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
