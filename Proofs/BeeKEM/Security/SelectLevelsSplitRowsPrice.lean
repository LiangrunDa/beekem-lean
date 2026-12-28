module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed encode)
open LeafChoice (blocked)
open TracePlan (required)
open Names (mandatory mask)
open Intervals (bias bill sample mix)
open RowBox (roof)
open Density (Dense)
open Levels.Retention (want level Good)

variable {i j : Slot q} {hh : 0 < h} {k B L r : Nat} {t : Transcript (User m)}
    {A : Finset (User m)} {w : Intervals.Weight} {c : Seed m q h}
    {α : Type} [Fintype α]

open Intervals (pivot support pressure)

theorem triple {x : ℝ} (nonneg : 0 ≤ x) (le : x ≤ (r : ℝ)) {s : Nat} (low : s ≤ r) :
    (pivot x s + 2)^s ≤ 3^r := by
  let a := pivot x s
  have under : (a : ℝ) ≤ x / ((s : ℝ)+1) :=
    Nat.floor_le (by positivity)
  have cap := ((le_div_iff₀ (by positivity)).mp under).trans le
  have bound : a * (s+1) ≤ r := by exact_mod_cast cap
  have pow (n : Nat) : n+1+2 ≤ 3^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ _ (n+1)]
      omega
  change (a+2)^s ≤ _
  generalize a = b at bound ⊢
  cases b with
  | zero =>
    exact (Nat.pow_le_pow_left (by decide : 0+2 ≤ 3) s).trans
      (Nat.pow_le_pow_right (by decide) low)
  | succ n =>
    refine (Nat.pow_le_pow_left (pow n) s).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans bound)

theorem price_count {M N : Profile m q} (c : Seed m q h) (T : Finset (Coord m q)) :
    bill c M N T ≤ 3^T.card * Lineage.volume T.toRight M := by
  have lim : pressure c N T ≤ (T.card : ℝ) :=
    Intervals.pressure_le.trans (Nat.cast_le.mpr (card_filter_le ..))
  exact Nat.mul_le_mul_right _ (triple Intervals.pressure_nonneg lim (card_filter_le ..))

theorem row_volume (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    rowFee hh k i t ≤ 3^(Activity.earlier i t).card * TracePlan.volume hh i t := by
  unfold rowFee charge
  refine (price_count _ _).trans ?_
  rw [right,positions,card_map]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Activity.row_count i t))

theorem height_bound (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    TracePlan.volume hh i t ≤ h^(Activity.earlier i t).card := by
  unfold TracePlan.volume Lineage.volume
  refine le_trans ?_ (Nat.pow_le_pow_right hh (Activity.row_count i t))
  rw [← prod_const]
  exact prod_le_prod fun j _ ↦ max_le hh (TracePlan.required_cap hh i t j)

theorem row_height (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    rowFee hh k i t ≤ (3*h)^(Activity.earlier i t).card := by
  rw [mul_pow]
  exact (row_volume hh k i t).trans (Nat.mul_le_mul_left _ (height_bound hh i t))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows
