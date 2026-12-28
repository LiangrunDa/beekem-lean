module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalWeight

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

namespace Weight

variable (w : Weight) {d l u : Nat}

def band (h d l u : Nat) :=
  univ.filter fun x : Fin (w.size h) ↦
    l ≤ w.draw (h := h) d x ∧ w.draw (h := h) d x ≤ u

def num (d l u : Nat) :=
  if d ≤ u then w.base else w.base * (w.step * (u+1-l))

def denom (d l u : Nat) :=
  if d ≤ u then w.den l else w.den l * w.den (u+1)

theorem denom_pos (d l u : Nat) : 0 < w.denom d l u := by
  unfold denom
  split
  · exact w.den_pos _
  exact Nat.mul_pos (w.den_pos _) (w.den_pos _)

theorem num_pos (d : Nat) (le : l ≤ u) : 0 < w.num d l u := by
  unfold num
  split
  · exact w.base_pos
  exact Nat.mul_pos w.base_pos (Nat.mul_pos w.step_pos (by omega))

theorem band_card (h : Nat) (fits : l ≤ d) (le : l ≤ u) (high : u < d) :
    (w.band h d l u).card = w.tail h l - w.tail h (u+1) := by
  have eq : w.band h d l u = w.above h d l \ w.above h d (u+1) := by
    ext x
    simp [band,above]
  have sub : w.above h d (u+1) ⊆ w.above h d l := by
    intro x mem
    exact mem_filter.mpr ⟨mem_univ _,(le.trans (Nat.le_succ _)).trans (mem_filter.mp mem).2⟩
  rw [eq,card_sdiff_of_subset sub,w.above_card h fits,w.above_card h high]

theorem tail_diff (lo : l ≤ h) (hi : u+1 ≤ h) :
    (w.tail h l - w.tail h (u+1)) * (w.den l * w.den (u+1)) =
      w.size h * (w.base * (w.step * (u+1-l))) := by
  rw [Nat.sub_mul,← mul_assoc,w.tail_eq lo,
    mul_comm (w.den l) (w.den (u+1)),← mul_assoc,w.tail_eq hi,← Nat.mul_sub]
  have eq : w.den (u+1) - w.den l = w.step * (u+1-l) := by
    rw [den,den,Nat.add_sub_add_left,Nat.mul_sub]
  rw [eq,mul_assoc]

theorem band_rate (cap : d ≤ h) (fits : l ≤ d) (le : l ≤ u) :
    (w.band h d l u).card * w.denom d l u = w.size h * w.num d l u := by
  by_cases full : d ≤ u
  · have eq : w.band h d l u = w.above h d l := by
      ext x
      simp only [band,above,mem_filter,and_iff_left ((w.draw_cap x d).trans full)]
    rw [eq,w.above_card h fits,denom,num,ite_eq_left full,ite_eq_left full]
    exact w.tail_eq (fits.trans cap)
  rw [w.band_card h fits le (not_le.mp full),denom,num,ite_eq_right full,ite_eq_right full]
  exact w.tail_diff (fits.trans cap) ((not_le.mp full).trans_le cap)

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
