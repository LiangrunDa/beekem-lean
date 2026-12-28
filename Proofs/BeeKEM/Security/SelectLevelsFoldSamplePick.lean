module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Scheme

open scoped Classical

variable {d w N : Nat} (E : Scheme d w)

def feasible (z a : Nat) : Prop := ∃ u, (z : ℝ)^a * E.risk u < 1

noncomputable def exponent (z : Nat) := Nat.findGreatest (E.feasible z) z

noncomputable def pick (z : Nat) :=
  if h : E.feasible z (E.exponent z) then h.choose else E.default

theorem pick_bound {a z : Nat} (pos : 1 ≤ z) (le : a ≤ z)
    (freq : 1/2 < E.chance (batch d w (z^a))) :
    (z : ℝ)^a * E.risk (E.pick z) < 1 := by
  have yes : E.feasible z a := by
    obtain ⟨u,ok⟩ := E.attainable (z^a) freq
    rw [Nat.cast_pow] at ok
    exact ⟨u,ok⟩
  have hi : a ≤ E.exponent z := Nat.le_findGreatest le yes
  have ok : E.feasible z (E.exponent z) := Nat.findGreatest_spec le yes
  rw [pick,dite_eq_left ok]
  have ge : (1 : ℝ) ≤ z := by exact_mod_cast pos
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ge hi)
    (E.risk_nonneg _)) ok.choose_spec

end Scheme

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning
