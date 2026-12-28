module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalSandwich

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Weight

variable (w)

theorem lower_le_price : (w.lower M T : ℝ) ≤ w.price c M N T := by
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_exp (div_nonneg w.upper_nonneg (by norm_num))

theorem exp_le_price : Real.exp (w.upper c N T / 2) ≤ w.price c M N T := by
  apply le_mul_of_one_le_left (Real.exp_pos _).le
  exact_mod_cast w.lower_pos

theorem budgets (base : w.base = 1) (le : Contains N M)
    (fits : w.Fits c M N T B) :
    w.lower M T ≤ B ∧ w.upper c N T ≤ 2 * ((Nat.log 2 B : ℝ) + 1) := by
  have hi := (w.sandwich base le).1.trans ((w.exact_iff le).mpr fits.2)
  refine ⟨by exact_mod_cast w.lower_le_price.trans hi,?_⟩
  let r := Nat.log 2 B + 1
  have bound : (B : ℝ) ≤ Real.exp (r * (1 : ℝ)) := by
    rw [Real.exp_natCast_mul]
    have strict : (B : ℝ) < 2^r := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    exact strict.le.trans (pow_le_pow_left₀ (by norm_num)
      (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1) _)
  have lim := Real.exp_le_exp.mp ((w.exp_le_price.trans hi).trans bound)
  simp only [r,Nat.cast_add,Nat.cast_one,mul_one] at lim
  linarith

theorem price_of_budgets (low : w.lower M T ≤ B) (high : w.upper c N T ≤ r) :
    w.price c M N T ≤ (↑(B * 2^r : Nat) : ℝ) := by
  rw [price,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine mul_le_mul (by exact_mod_cast low) ?_ (Real.exp_pos _).le (by positivity)
  refine (Real.exp_le_exp.mpr (show w.upper c N T / 2 ≤ (r : ℝ) * (1/2) by linarith)).trans ?_
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (by simpa only [one_add_one_eq_two] using exp_half_le zero_le_one le_rfl) _

theorem fits_of_budgets (base : w.base = 1) (le : Contains N M) (fits : bounds c M T)
    (low : w.lower M T ≤ B) (high : w.upper c N T ≤ r) :
    w.Fits c M N T ((B * 2^r)^2) := by
  refine ⟨fits,(w.exact_iff le).mp ((w.sandwich base le).2.trans ?_)⟩
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ ((Nat.cast_nonneg _).trans w.lower_le_price)
    (w.price_of_budgets low high) _

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
