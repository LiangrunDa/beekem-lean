module

public import Proofs.BeeKEM.PPT.Frontier.CensusLine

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

variable {U : Type} {P : Suite} {n r v : Nat}
open Lottery.Retry (mean)
open Classical Finset

namespace Board

variable [DecidableEq U] (B : Board U P n)
    (A : Voters U P n r) (D : Voters U P n v) (E : Transcript U → Prop)

noncomputable def selected : Finset (Line U) :=
  (B.scripts A ∪ B.scripts D).filter fun l ↦ E (B.finish (none,∅) l)

noncomputable def contrast (l : Line U) : ℝ :=
  B.freq A true l - B.freq A false l

noncomputable def mass (l : Line U) : ℝ :=
  B.freq A true l + B.freq A false l + B.freq D true l + B.freq D false l

noncomputable def gap : ℝ :=
  ∑ l ∈ B.selected A D E, (B.contrast A l - B.contrast D l)

theorem gap_eq (yes : ∀ t, E t → t.guess = true) :
    B.gap A D E = diff (B.avg A E) - diff (B.avg D E) := by
  let L := B.scripts A ∪ B.scripts D
  have X := B.freq_sum A E L yes subset_union_left
  have Y := B.freq_sum D E L yes subset_union_right
  simp only [gap,selected,contrast,sum_sub_distrib,diff]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (X true) (X false))
    (congrArg₂ (· - ·) (Y true) (Y false))

theorem gap_bound (yes : ∀ t, E t → t.guess = true) (ε : ℝ) (pos : 0 ≤ ε)
    (ok : ∀ l ∈ B.selected A D E,
      |B.contrast A l - B.contrast D l| ≤ ε * B.mass A D l) : |B.gap A D E| ≤ 4 * ε := by
  let L := B.scripts A ∪ B.scripts D
  have X (b : Bool) := (B.freq_sum A E L yes subset_union_left b).le.trans (B.avg_le A E b)
  have Y (b : Bool) := (B.freq_sum D E L yes subset_union_right b).le.trans (B.avg_le D E b)
  exact relative _ (B.freq A true) (B.freq A false) (B.freq D true) (B.freq D false) ε pos
    (X true) (X false) (Y true) (Y false) ok

end Board

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
