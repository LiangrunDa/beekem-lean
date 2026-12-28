module

public import Proofs.BeeKEM.Security.SelectLevelsSurvey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Survey

variable {w : Nat → Nat} (E : ∀ z, Nat → Survey (w z))

def Frequent : Prop :=
  ∀ t : Nat → Nat, PolyBound t → ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k →
    1 / 2 < (E z k).chance (t z)

def RareConflict : Prop :=
  ∀ t : Nat → Nat, PolyBound t → UniformSmall (fun z k ↦
    ENNReal.ofReal (1 - (E z k).chance (t z)))

noncomputable def least (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((E z k).risk (E z k).best)

def Possible : Prop :=
  ∃ a : ∀ z, Nat → Bits (w z),
    UniformSmall (fun z k ↦ ENNReal.ofReal ((E z k).risk (a z k)))

variable {E}

theorem Frequent.small (pw : PolyBound w) (freq : Frequent E) : UniformSmall (least E) := by
  refine UniformSmall.iff_accuracy.mpr fun d ↦ ?_
  have pd : PolyBound (fun z ↦ z^d) := ⟨d,0,fun _ _ ↦ le_rfl⟩
  obtain ⟨l,high⟩ := freq _ (pd.mul (pw.add (PolyBound.const 1)))
  refine ⟨l, fun z hz k hk ↦ ?_⟩
  have low := (E z k).best_bound (z^d) (high z hz k hk)
  rw [least, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
  rw [Nat.cast_pow] at low
  exact low.le

theorem small_iff_possible : UniformSmall (least E) ↔ Possible E := by
  refine ⟨fun small ↦ ⟨fun z k ↦ (E z k).best, small⟩, ?_⟩
  rintro ⟨a,small⟩
  exact small.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ((E z k).best_le (a z k))

theorem Possible.rare (ok : Possible E) : RareConflict E := by
  obtain ⟨a,small⟩ := ok
  intro t pt
  refine (small.mul_poly pt).mono fun z k _ ↦ ?_
  refine (ENNReal.ofReal_le_ofReal ((E z k).lower (t z) (a z k))).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem RareConflict.frequent (rare : RareConflict E) : Frequent E := by
  intro t pt
  obtain ⟨l,bound⟩ := (rare t pt).accuracy 1
  refine ⟨max 3 l, fun z hz k hk ↦ ?_⟩
  obtain ⟨large,late⟩ := max_le_iff.mp hz
  have low := bound z late k hk
  rw [pow_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_one] at low
  have ge : (3:ℝ) ≤ z := by exact_mod_cast large
  by_contra! no
  nlinarith

theorem frequent_iff (pw : PolyBound w) : Frequent E ↔ Possible E :=
  ⟨fun freq ↦ small_iff_possible.mp (freq.small pw),fun ok ↦ ok.rare.frequent⟩

theorem rare_iff (pw : PolyBound w) : RareConflict E ↔ Frequent E :=
  ⟨RareConflict.frequent,fun freq ↦ ((frequent_iff pw).mp freq).rare⟩

end Survey

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
