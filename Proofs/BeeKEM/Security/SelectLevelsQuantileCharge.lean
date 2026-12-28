module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileMinimum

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

def minimum (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  2 ^ TracePlan.count hh i t * TracePlan.volume hh i t

theorem minimum_eq (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    minimum hh i t = charge (required hh i t) (touched i t.log) := by
  rw [charge_eq,support_eq h]
  rfl

theorem Affordable.minimum_le (ok : Affordable c B k R i t) (hh : 0 < h) :
    minimum hh i t ≤ (2*h)^R * B := by
  obtain ⟨M,T,good,few,_,paid⟩ := ok
  rw [minimum_eq]
  have le := TracePlan.least_required hh good.1 good.2.1.ge
  exact (charge_mono le (Subset.refl _)).trans ((charge_edits hh few good.2.2).trans
    (Nat.mul_le_mul_left _ (charge_le_bill.trans paid)))

theorem minimum_le_fee : minimum hh i t ≤ fee hh k i t := by
  rw [minimum_eq,fee_eq]
  exact charge_le_bill

theorem fee_le : (fee hh k i t : ℝ) ≤ minimum hh i t * Real.exp (load hh k i t) := by
  let s := TracePlan.count hh i t
  let x := load hh k i t
  have bound : ((pivot x s : ℝ)+2)^s ≤ (2 : ℝ)^s * Real.exp x := by
    simpa [one_add_one_eq_two] using pivot_power (x := x) pressure_nonneg s Nat.one_pos
  rw [fee,minimum,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_add,Nat.cast_ofNat,mul_right_comm _ _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)

theorem fee_of_load {U : Nat} (low : minimum hh i t ≤ B)
    (high : Real.exp (load hh k i t) ≤ U) : fee hh k i t ≤ B * U := by
  have hi : (fee hh k i t : ℝ) ≤ (B : ℝ) * U :=
    fee_le.trans (mul_le_mul (by exact_mod_cast low) high (Real.exp_pos _).le (by positivity))
  exact_mod_cast hi

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
