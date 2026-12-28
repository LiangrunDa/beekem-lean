module

public import Proofs.BeeKEM.Security.SelectLevelsActivityRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Activity

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Ranked (adds)
open LeafChoice (blocked)
open Participation (authors silent)
open TracePlan (required)

variable {i j : Slot q} {hh : 0 < h} {k r : Nat} {t : Transcript (User m)}

open Intervals (pivot load fee minimum pressure limited)
open Levels.Retention (want level)
open RowBox (roof)

theorem dyadic {x : ℝ} (nonneg : 0 ≤ x) (le : x ≤ (r : ℝ)) (s : Nat) :
    (pivot x s + 2)^s ≤ 2^s * 2^r := by
  let a := pivot x s
  have under : (a : ℝ) ≤ x / ((s : ℝ)+1) :=
    Nat.floor_le (by positivity)
  have cap := ((le_div_iff₀ (by positivity)).mp under).trans le
  have bound : a * (s+1) ≤ r := by exact_mod_cast cap
  have double : a+2 ≤ 2^(a+1) := Nat.lt_two_pow_self
  refine (Nat.pow_le_pow_left double s).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,one_mul]
  rw [Nat.mul_add,mul_one] at bound
  omega

theorem pressure_count (c : Replay.Mixed.Seed m q h) (M : Profile m q)
    (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    pressure c (roof (Evidence.byLog q h k t) M) (touched i t.log) ≤
      (((blocked k t).card + (earlier i t).card : Nat) : ℝ) := by
  let T := limited c (roof (Evidence.byLog q h k t) M) (touched i t.log)
  have left : T.toLeft ⊆ blocked k t := by
    intro b mem
    have lt := (mem_filter.mp (mem_toLeft.mp mem)).2
    rw [LeafChoice.mem_blocked (q := q) (h := h)]
    change ((Evidence.byLog q h k t).initial b).toNat < (c.1 b).toNat at lt
    apply Bool.eq_false_iff.mpr
    intro eq
    rw [eq] at lt
    cases v : c.1 b <;> simp [v] at lt
  have right : T.toRight ⊆ (touched i t.log).toRight :=
    fun _ mem ↦ mem_toRight.mpr (mem_filter.mp (mem_toRight.mp mem)).1
  refine Intervals.pressure_le.trans (Nat.cast_le.mpr ?_)
  change T.card ≤ _
  rw [← card_toLeft_add_card_toRight]
  exact Nat.add_le_add (card_le_card left) ((card_le_card right).trans (row_count i t))

theorem fee_dyadic (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    fee hh k i t ≤ minimum hh i t * 2^((blocked k t).card + (earlier i t).card) := by
  have le : load hh k i t ≤ (((blocked k t).card + (earlier i t).card : Nat) : ℝ) :=
    pressure_count _ _ _ _ _
  unfold fee minimum
  refine (Nat.mul_le_mul_right _ (dyadic Intervals.pressure_nonneg le _)).trans_eq ?_
  ac_rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Activity
