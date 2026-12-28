module

public import Proofs.BeeKEM.Security.CommonSampleBalance
public import Proofs.BeeKEM.Security.RetryPoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery.Retry (mean)
open AllowedTargets

variable {P : Suite} {n m q h k L d M u a r w : Nat}

open Lottery.Retry (Dense hits failed)
variable (C : Menu m q w) (k : Nat) (use : Access m)

def check (t : Transcript (User m)) (j : Fin w) : Bool := fits use k t (C.mask j)

def scarce (t : Transcript (User m)) (a : Nat) : Prop := ¬ Dense a (check C k use t)

theorem scarce_iff (t : Transcript (User m)) (a : Nat) :
    scarce C k use t a ↔ a * (hits (check C k use t)).card < w := Nat.not_le

include C in
theorem full (L : Nat) : 0 < w^L :=
  Nat.pow_pos (lt_of_le_of_lt (Nat.zero_le _) C.fallback.isLt)

def sample (len : 0 < L) : Menus m q (w^L) L := fun s ↦ C.draw len s

theorem failed_iff (len : 0 < L) (t : Transcript (User m)) (s : Fin (w^L)) :
    (sample C len s).chosen k use t = false ↔ s ∈ failed (check C k use t) L := by
  rw [failed, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  simp only [sample, ← Bool.not_eq_true, C.draw_chosen, not_exists, check, fits_iff]

noncomputable def error (r : Nat) : ℝ := 1 / 2^r

theorem error_nonneg (r : Nat) : 0 ≤ error r := by unfold error; positivity

theorem error_le (r : Nat) : error r ≤ 1 := by
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem error_eq (r : Nat) : error r = Lottery.Retry.delta 0 r := by
  simp [error,Lottery.Retry.delta]

variable (pos : 0 < a) (rep : 0 < r)

include pos in
theorem unlikely (t : Transcript (User m)) (rich : ¬ scarce C k use t a) :
    ((failed (check C k use t) (a*r)).card : ℝ) ≤
      ((w^(a*r) : Nat) : ℝ) * error r := by
  have le := Lottery.Retry.count pos (not_not.mp rich) r
  rw [error, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^r)).mpr
  rw [mul_comm]
  exact_mod_cast le

variable {Ω : Type}

theorem point (p : Residual.Rule m) (f : Ω → Transcript (User m)) (x : Ω) :
    let t := fun x ↦ Mass.positive (f x)
    let T := fun s ↦ {y | p (t y) = true ∧ (sample C (Nat.mul_pos pos rep) s).chosen k use (t y) = false}
    let E := {y | p (t y) = true ∧ scarce C k use (t y) a}
    let U := {y | p (t y) = true}
    (∑ s, (T s).indicator (1 : Ω → ℝ) x) ≤ ((w^(a*r) : Nat) : ℝ) *
      ((1 - error r) * E.indicator 1 x + error r * U.indicator 1 x) := by
  classical
  intro t T E U
  by_cases sc : p (t x) = true
  · have above : x ∈ U := sc
    by_cases low : scarce C k use (t x) a
    · have inside : x ∈ E := ⟨sc,low⟩
      rw [Set.indicator_of_mem inside, Set.indicator_of_mem above, Pi.one_apply,
        mul_one, mul_one, sub_add_cancel, mul_one]
      have cmp : ∀ s, (T s).indicator (1 : Ω → ℝ) x ≤ 1 :=
        fun s ↦ by
          by_cases inT : x ∈ T s <;> simp [inT]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ cmp s)
    · have outside : x ∉ E := fun h ↦ low h.2
      rw [Set.indicator_of_notMem outside, Set.indicator_of_mem above, Pi.one_apply,
        mul_zero, mul_one, zero_add]
      simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, sc, true_and,
        Pi.one_apply, Finset.sum_boole]
      have eq : (Finset.univ.filter fun s ↦
          (sample C (Nat.mul_pos pos rep) s).chosen k use (t x) = false) =
          failed (check C k use (t x)) (a*r) := by
        ext s
        exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans
          (failed_iff C k use _ _ _)
      rw [eq]
      exact unlikely C k use pos (t x) low
  · have no : ∀ s, x ∉ T s := fun _ h ↦ sc h.1
    have outside : x ∉ E := fun h ↦ sc h.1
    have off : x ∉ U := sc
    simp [Set.indicator_of_notMem, no, outside, off]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample
