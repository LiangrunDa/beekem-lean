module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsFamily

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

def minimum (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  Intervals.charge (required hh i t) (positions i t)

theorem minimum_eq (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    minimum hh i t = 2^(Intervals.support (required hh i t) (positions i t)).card *
      TracePlan.volume hh i t := by
  rw [minimum,Intervals.charge_eq,right]
  rfl

theorem minimum_le (hh : 0 < h) (yes : enough q h k L B i t) : minimum hh i t ≤ B := by
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le yes))
  obtain ⟨a,M,good,_,cheap⟩ := mem_qualified.mp hp
  have le := TracePlan.least_required hh good.1 good.2.1.ge
  exact (Intervals.charge_mono le (Subset.refl _)).trans (Intervals.charge_le_bill.trans cheap)

theorem volume_le (hh : 0 < h) (yes : enough q h k L B i t) :
    TracePlan.volume hh i t ≤ B := by
  have low := minimum_le hh yes
  rw [minimum_eq] at low
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans low

noncomputable def load (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let M := required hh i t
  let T := positions i t
  Intervals.pressure (column h M T) (roof (Evidence.byLog q h k t) M) T

theorem load_le (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    load hh k i t ≤ ((Activity.earlier i t).card : ℝ) := by
  have le : (positions i t).card ≤ (Activity.earlier i t).card := by
    rw [positions,card_map]
    exact Activity.row_count i t
  exact Intervals.pressure_le.trans (Nat.cast_le.mpr ((card_filter_le ..).trans le))

theorem minimum_upper (small : load hh k i t ≤ (r : ℝ)) :
    rowFee hh k i t ≤ minimum hh i t * 2^r := by
  rw [minimum,Intervals.charge_eq]
  unfold rowFee charge bill Intervals.choice
  refine (Nat.mul_le_mul_right _ (Activity.dyadic Intervals.pressure_nonneg small _)).trans_eq ?_
  ac_rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows
