module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSamplePick

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Scheme

variable {d w : Nat → Nat} (E : ∀ z, Nat → Scheme (d z) (w z))

def Frequent : Prop :=
  ∀ n, PolyBound n → ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → 1/2 < (E z k).chance (n z)

def Often : Prop :=
  ∀ a : Nat, ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k →
    1/2 < (E z k).chance (batch (d z) (w z) (z^a))

def Rare : Prop :=
  ∀ n, PolyBound n → UniformSmall (fun z k ↦ ENNReal.ofReal (1 - (E z k).chance (n z)))

def Possible : Prop :=
  ∃ f : ∀ z k, (E z k).Advice,
    UniformSmall (fun z k ↦ ENNReal.ofReal ((E z k).risk (f z k)))

noncomputable def loss (z k : Nat) :=
  ENNReal.ofReal ((E z k).risk ((E z k).pick z))

variable {E}

theorem Often.small (yes : Often E) : UniformSmall (loss E) := by
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨l,high⟩ := yes a
  refine ⟨max l (max 1 a),fun z hz k pos ↦ ?_⟩
  have low := (E z k).pick_bound (a := a) (z := z) (by omega) (by omega)
    (high z (by omega) k pos)
  rw [loss,← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  exact low.le

theorem Frequent.often (yes : Frequent E) (pd : PolyBound d) (pw : PolyBound w) : Often E :=
  fun a ↦ yes _ (batch_poly pd pw (B := fun z ↦ z^a) ⟨a,0,fun _ _ ↦ le_rfl⟩)

theorem Possible.rare (yes : Possible E) : Rare E := by
  obtain ⟨f,small⟩ := yes
  intro n pn
  refine (small.mul_poly pn).mono fun z k _ ↦ ?_
  apply (ENNReal.ofReal_le_ofReal ((E z k).lower (n z) (f z k))).trans
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem Rare.frequent (yes : Rare E) : Frequent E := by
  intro n pn
  obtain ⟨l,bound⟩ := (yes n pn).accuracy 1
  refine ⟨max 3 l, fun z hz k hk ↦ ?_⟩
  obtain ⟨large,late⟩ := max_le_iff.mp hz
  have low := bound z late k hk
  rw [pow_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_one] at low
  have ge : (3:ℝ) ≤ z := by exact_mod_cast large
  by_contra! no
  nlinarith

theorem frequent_iff (pd : PolyBound d) (pw : PolyBound w) : Frequent E ↔ Possible E :=
  ⟨fun yes ↦ ⟨fun z k ↦ (E z k).pick z,(yes.often pd pw).small⟩,fun yes ↦ yes.rare.frequent⟩

theorem rare_iff (pd : PolyBound d) (pw : PolyBound w) : Rare E ↔ Often E :=
  ⟨fun yes ↦ yes.frequent.often pd pw,fun yes ↦
    Possible.rare ⟨fun z k ↦ (E z k).pick z,yes.small⟩⟩

end Scheme

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning
