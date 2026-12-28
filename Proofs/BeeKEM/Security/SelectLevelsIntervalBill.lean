module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalTune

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

def bias (j : Nat) : Weight := ⟨1,j+1,Nat.one_pos,Nat.succ_pos _⟩

noncomputable def choice (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :=
  pivot (pressure c N T) (support M T).card

noncomputable def bill (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :=
  (choice c M N T + 2)^(support M T).card * Lineage.volume T.toRight M

theorem choice_le : choice c M N T ≤ Fintype.card (Coord m q) :=
  pivot_le pressure_nonneg pressure_bound _

theorem volume_pos : 0 < Lineage.volume T.toRight M :=
  prod_pos fun _ _ ↦ Nat.one_pos.trans_le (le_max_left ..)

theorem support_power : 2^(support M T).card ≤ bill c M N T := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ volume_pos)
  exact Nat.pow_le_pow_left (Nat.le_add_left ..) _

theorem bill_le_price (w : Weight) :
    (bill c M N T : ℝ) ≤ w.price c M N T ^ 2 := by
  let s := (support M T).card
  have power : ((choice c M N T : ℝ) + 2)^s ≤
      ((w.step : ℝ)+1)^s * Real.exp (w.upper c N T) := by
    rw [w.upper_eq]
    exact pivot_power pressure_nonneg _ w.step_pos
  have size : ((w.step : ℝ)+1)^s ≤ (w.lower M T : ℝ) := by exact_mod_cast w.lower_power
  have vol : (Lineage.volume T.toRight M : ℝ) ≤ w.lower M T := by exact_mod_cast w.lower_volume
  rw [bill,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Weight.price,
    mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
  calc
    _ ≤ ((w.lower M T : ℝ) * Real.exp (w.upper c N T)) * (w.lower M T : ℝ) :=
      mul_le_mul (power.trans (mul_le_mul_of_nonneg_right size (Real.exp_pos _).le))
        vol (by positivity) (by positivity)
    _ = _ := by ring

theorem bill_le (base : w.base = 1) (le : Contains N M) (fits : w.Fits c M N T B) :
    bill c M N T ≤ B^2 := by
  have hi := (w.sandwich base le).1.trans ((w.exact_iff le).mpr fits.2)
  have pos := (Nat.cast_nonneg _).trans (w.lower_le_price (c := c) (M := M) (N := N) (T := T))
  exact_mod_cast ((bill_le_price w).trans (pow_le_pow_left₀ pos hi 2))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
