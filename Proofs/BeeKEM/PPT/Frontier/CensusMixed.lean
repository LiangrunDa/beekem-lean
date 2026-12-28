module

public import Proofs.BeeKEM.PPT.Frontier.CensusCells
public import Proofs.BeeKEM.PPT.Frontier.CensusAsk
public import Proofs.BeeKEM.PPT.Frontier.CensusRead

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Census

variable {M Q n r : Nat} {P : Suite}
open Classical Finset

namespace Board

variable (B : Board (User M) P n) (A : Voters (User M) P n r)
    (Y : Fin r → Copies.Bank P M Q) (E : Transcript (User M) → Prop)

theorem nonneg (i j : Nat) (l : Line (User M)) : 0 ≤ B.cell A Y i j l := by
  unfold cell freq
  positivity

theorem zero_ask (i j : Nat) (l : Line (User M)) (h : ¬ Asks i l) :
    box (B.cell A Y) i j l = 0 := by
  simp only [box,cell,freq_no_ask _ _ _ i l h,sub_self]

theorem zero_read (i j : Nat) (l : Line (User M)) (h : ¬ Reads j l) :
    box (B.cell A Y) i j l = 0 := by
  simp only [box,cell,freq_no_read _ _ j l h,sub_self]

theorem bound {d : Nat} (lim : ∀ a, (A a).Within d) (ε : ℝ) (pos : 0 ≤ ε)
    (ok : ∀ i < d, ∀ j < d, ∀ l ∈ B.selected A (replaceAll A Y) E, Asks i l → Reads j l →
      |box (B.cell A Y) i j l| ≤ ε * weight (B.cell A Y) i j l) :
    |B.gap A (replaceAll A Y) E| ≤ (d : ℝ)^2 * (4 * ε) := by
  unfold gap
  rw [sum_congr rfl (B.corners A Y E lim)]
  refine grid_bound (B.cell A Y) d _ ε pos (fun _ _ ↦ freq_le ..) ?_
  intro i hi j hj l hl
  have mass : 0 ≤ weight (B.cell A Y) i j l :=
    add_nonneg (add_nonneg (add_nonneg (B.nonneg ..) (B.nonneg ..)) (B.nonneg ..)) (B.nonneg ..)
  by_cases a : Asks i l
  · by_cases c : Reads j l
    · exact ok i hi j hj l hl a c
    rw [zero_read _ _ _ _ _ _ c,abs_zero]
    exact mul_nonneg pos mass
  rw [zero_ask _ _ _ _ _ _ a,abs_zero]
  exact mul_nonneg pos mass

end Board

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
