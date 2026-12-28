module

public import Proofs.BeeKEM.Security.SelectLevelsReentryPressure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Reentry

open TracePlan (chosen required roster Ordered)
open Cover (touched)
open LeafChoice (rowCosts blocked)
open SplitRows (positions rowFee column)
open Intervals (support limited pressure pivot)
open RowBox (roof)
open Replay (RealLog)

variable {hh : 0 < h} {i j : Slot q} {k : Nat} {t : Transcript (User m)}

open Levels.Retention (level want)

theorem cap_pos (pos : 0 < width hh i t) :
    0 < (Intervals.cap h (required hh i t) (positions i t)).val := by
  obtain ⟨a,mem⟩ := card_pos.mp pos
  obtain ⟨on,high⟩ := mem_filter.mp mem
  obtain ⟨j,touch,rfl⟩ := mem_map.mp on
  have below : (required hh i t).keep j ≤ Intervals.peak (required hh i t) (positions i t) :=
    Finset.le_sup (f := (required hh i t).keep) (by rw [SplitRows.right]; exact touch)
  exact lt_min (lt_of_lt_of_le high below) hh

theorem held_le (pos : 0 < width hh i t) : held k i t ≤ load hh k i t := by
  let M := required hh i t
  let T := positions i t
  let N := roof (Evidence.byLog q h k t) M
  let c := column h M T
  let F := T.filter fun a ↦ level N a = 0
  have sub : F ⊆ limited c N T := by
    intro a mem
    obtain ⟨on,zero⟩ := mem_filter.mp mem
    refine mem_filter.mpr ⟨on,?_⟩
    rw [zero]
    obtain ⟨j,_,rfl⟩ := mem_map.mp on
    exact cap_pos pos
  rw [held_eq hh M]
  change F.card ≤ ⌊pressure c N T⌋₊
  apply Nat.le_floor
  calc
    (F.card : ℝ) = ∑ _a ∈ F, (1 : ℝ) := by simp
    _ = ∑ a ∈ F, (1 : ℝ) / (level N a + 1) := by
      refine sum_congr rfl fun a mem ↦ ?_
      simp [(mem_filter.mp mem).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

theorem load_shallow (simple : deep hh i t = ∅) (pos : 0 < width hh i t) :
    load hh k i t = held k i t := by
  rw [width,support_count _ (Evidence.byLog q h k t)] at pos
  have one := single_cap simple (card_pos.mp pos)
  simp only [load,pressure_one _ one,Nat.floor_natCast,held]

theorem volume_lower : 2^(deep hh i t).card ≤ TracePlan.volume hh i t := by
  rw [volume_eq,← prod_const]
  exact prod_le_prod fun _ mem ↦ (mem_filter.mp mem).2

theorem fee_formula :
    rowFee hh k i t = factor (load hh k i t) (width hh i t) * TracePlan.volume hh i t := by
  unfold rowFee SplitRows.charge Intervals.bill Intervals.choice
  rw [rate_eq,SplitRows.right]
  rfl

def base (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  if deep hh i t = ∅ then held k i t
  else ((touched i t.log).toRight.card + held k i t) / 2

def upper (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  factor (base hh k i t) (width hh i t) * h^(deep hh i t).card

def lower (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  factor (held k i t) (width hh i t) * 2^(deep hh i t).card

theorem fee_bounds : lower hh k i t ≤ rowFee hh k i t ∧ rowFee hh k i t ≤ upper hh k i t := by
  rw [fee_formula,lower,upper]
  refine ⟨Nat.mul_le_mul ?_ volume_lower,Nat.mul_le_mul ?_ volume_le⟩
  · rcases Nat.eq_zero_or_pos (width hh i t) with eq|pos
    · simp [factor,eq]
    exact factor_mono (held_le pos) _
  rcases Nat.eq_zero_or_pos (width hh i t) with eq|pos
  · simp [factor,eq]
  apply factor_mono
  unfold base
  split
  · rename_i simple
    exact (load_shallow simple pos).le
  exact load_le

theorem no_internal (simple : deep hh i t = ∅) :
    rowFee hh k i t = factor (held k i t) (width hh i t) := by
  have both := fee_bounds (hh := hh) (k := k) (i := i) (t := t)
  simp only [lower,upper,base,simple,card_empty,pow_zero,mul_one] at both
  exact le_antisymm both.2 both.1

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
