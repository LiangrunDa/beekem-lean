module

public import Proofs.BeeKEM.Security.RetryMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

variable (C : Menu m q w) (k : Nat) (length : 0 < L)
    (pos : 0 < a) (rep : 0 < r)

noncomputable def delta (q r : Nat) : ℝ := ((q+1 : Nat) : ℝ) / 2^r

theorem total (C : Menu m q w) (L : Nat) : 0 < w^L :=
  Nat.pow_pos (lt_of_le_of_lt (Nat.zero_le _) C.fallback.isLt)

theorem delta_nonneg (q r : Nat) : 0 ≤ delta q r := by unfold delta; positivity

theorem point {Ω : Type} (f : Ω → Transcript (User m)) (x : Ω)
    (rich : Game.Accept k true (f x) → clear q k (f x) = true → Rich C k (f x) a) :
    let T := fun s ↦ {y | Residual.outside (screen (table C (Nat.mul_pos pos rep) s) k) k (f y)}
    let E := {y | Residual.outside (clear q k) k (f y)}
    let extra := (∑ s, (T s).indicator (1 : Ω → ℝ) x) - ((w^(a*r) : Nat) : ℝ) * E.indicator 1 x
    0 ≤ extra ∧ extra ≤ ((w^(a*r) : Nat) : ℝ) * delta q r := by
  classical
  intro T E extra
  have zero := mul_nonneg (Nat.cast_nonneg (α := ℝ) (w^(a*r))) (delta_nonneg q r)
  by_cases sc : Game.Accept k true (f x)
  · cases h : clear q k (f x) with
    | false =>
      have all : ∀ s, x ∈ T s := by
        intro s
        exact ⟨sc,Bool.eq_false_iff.mpr fun got ↦ Bool.false_ne_true (h.symm.trans (clears _ _ _ got))⟩
      have bad : x ∈ E := ⟨sc,h⟩
      have eq : extra = 0 := by simp [extra,Set.indicator_of_mem,all,bad]
      rw [eq]
      exact ⟨le_rfl,zero⟩
    | true =>
      have good : x ∉ E := fun bad ↦ Bool.false_ne_true (bad.2.symm.trans h)
      have eq : extra = ((uncovered C k (f x) (Nat.mul_pos pos rep)).card : ℝ) := by
        unfold extra
        rw [Set.indicator_of_notMem good, mul_zero, sub_zero]
        simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Residual.outside, sc,
          true_and, Pi.one_apply, Finset.sum_boole, uncovered]
      rw [eq]
      refine ⟨by positivity, ?_⟩
      have le := missing C k (f x) pos rep (rich sc h)
      rw [delta, ← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^r)).mpr
      rw [mul_comm, mul_comm _ ((q+1 : Nat) : ℝ)]
      exact_mod_cast le
  · have none : ∀ s, x ∉ T s := fun _ bad ↦ sc bad.1
    have good : x ∉ E := fun bad ↦ sc bad.1
    have eq : extra = 0 := by simp [extra,Set.indicator_of_notMem,none,good]
    rw [eq]
    exact ⟨le_rfl,zero⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
