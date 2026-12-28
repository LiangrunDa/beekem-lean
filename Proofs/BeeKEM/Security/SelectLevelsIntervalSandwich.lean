module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalEstimate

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

def lower (M : Profile m q) (T : Finset (Coord m q)) :=
  ∏ a ∈ T, w.den (level M a)

noncomputable def upper (c : Seed m q h) (N : Profile m q) (T : Finset (Coord m q)) : ℝ :=
  ∑ a ∈ T, w.penalty (want c a) (level N a)

noncomputable def price (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) : ℝ :=
  w.lower M T * Real.exp (w.upper c N T / 2)

noncomputable def exactPrice (c : Seed m q h) (M N : Profile m q)
    (T : Finset (Coord m q)) : ℝ := (w.cost c M N T : ℝ) / w.credit c M N T

theorem lower_pos : 0 < w.lower M T :=
  prod_pos fun _ _ ↦ w.den_pos _

theorem upper_nonneg : 0 ≤ w.upper c N T :=
  sum_nonneg fun _ _ ↦ (w.penalty_bounds _ _).1

theorem price_prod (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :
    w.price c M N T = ∏ a ∈ T, w.estimate (want c a) (level M a) (level N a) := by
  simp only [price,lower,upper,Nat.cast_prod,sum_div,Real.exp_sum,estimate,prod_mul_distrib]

theorem exact_prod (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :
    w.exactPrice c M N T = ∏ a ∈ T, w.ratio (want c a) (level M a) (level N a) := by
  simp only [exactPrice,cost,credit,ratio,Nat.cast_prod,prod_div_distrib]

theorem sandwich (base : w.base = 1) (le : Contains N M) :
    w.price c M N T ≤ w.exactPrice c M N T ∧ w.exactPrice c M N T ≤ w.price c M N T ^ 2 := by
  rw [w.exact_prod,w.price_prod,← prod_pow]
  constructor
  · exact prod_le_prod₀ (fun _ _ ↦ (w.estimate_pos ..).le)
      fun a _ ↦ (w.ratio_bounds base _ (Retention.level_le le a)).1
  apply prod_le_prod₀
  · intro a _
    exact (w.estimate_pos ..).le.trans (w.ratio_bounds base _ (Retention.level_le le a)).1
  exact fun a _ ↦ (w.ratio_bounds base _ (Retention.level_le le a)).2

theorem exact_iff (le : Contains N M) :
    w.exactPrice c M N T ≤ B ↔ w.cost c M N T ≤ B * w.credit c M N T := by
  have pos : 0 < (w.credit c M N T : ℝ) := by exact_mod_cast w.credit_pos le
  rw [exactPrice,div_le_iff₀ pos]
  norm_cast

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
