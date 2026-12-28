module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalProduct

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

structure Weight where
  base : Nat
  step : Nat
  base_pos : 0 < base
  step_pos : 0 < step

namespace Weight

def unit : Weight := ⟨1,1,Nat.one_pos,Nat.one_pos⟩

variable (w : Weight) {d l u : Nat}

def den (j : Nat) := w.base + w.step*j

theorem den_pos (j : Nat) : 0 < w.den j :=
  w.base_pos.trans_le (Nat.le_add_right ..)

theorem den_mono (le : l ≤ u) : w.den l ≤ w.den u :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _

def size (h : Nat) := Nat.factorial (w.den h)

theorem size_pos (h : Nat) : 0 < w.size h := Nat.factorial_pos _

def tail (h j : Nat) := (w.size h * w.base) / w.den j

theorem tail_eq (le : l ≤ h) :
    w.tail h l * w.den l = w.size h * w.base := by
  apply Nat.div_mul_cancel
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial (w.den_pos _) (w.den_mono le)) _

theorem tail_mono (h : Nat) (le : l ≤ u) : w.tail h u ≤ w.tail h l :=
  Nat.div_le_div_left (w.den_mono le) (w.den_pos l)

theorem tail_zero (h : Nat) : w.tail h 0 = w.size h := by
  apply Nat.eq_of_mul_eq_mul_right w.base_pos
  simpa only [den,mul_zero,add_zero] using w.tail_eq (Nat.zero_le h)

def draw (d : Nat) (x : Fin (w.size h)) :=
  Nat.findGreatest (fun j ↦ x.val < w.tail h j) d

theorem draw_cap (x : Fin (w.size h)) (d : Nat) : w.draw (h := h) d x ≤ d :=
  Nat.findGreatest_le _

theorem draw_ge (x : Fin (w.size h)) (le : l ≤ d) :
    l ≤ w.draw (h := h) d x ↔ x.val < w.tail h l := by
  refine ⟨fun reach ↦ ?_,fun yes ↦ Nat.le_findGreatest le yes⟩
  have yes : x.val < w.tail h (w.draw (h := h) d x) := by
    exact Nat.findGreatest_spec (P := fun j ↦ x.val < w.tail h j) (Nat.zero_le d)
      ((w.tail_zero h).symm ▸ x.isLt)
  exact yes.trans_le (w.tail_mono h reach)

def above (h d l : Nat) :=
  univ.filter fun x : Fin (w.size h) ↦ l ≤ w.draw (h := h) d x

theorem above_card (h : Nat) (le : l ≤ d) :
    (w.above h d l).card = w.tail h l := by
  simp only [above,w.draw_ge _ le,Fin.card_filter_val_lt]
  have bound := w.tail_mono h (Nat.zero_le l)
  rw [tail_zero] at bound
  exact min_eq_right bound

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
