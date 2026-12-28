module

public import Proofs.BeeKEM.PPT.Frontier.CensusPivot
public import Proofs.BeeKEM.PPT.Frontier.CensusShift
public import Proofs.BeeKEM.PPT.Frontier.CensusSupport
public import Proofs.BeeKEM.PPT.Frontier.CensusGrid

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

noncomputable def cell (i j : Nat) :=
  (B.pivot j).freq (fun a ↦ shift (Y a) i (A a)) false

theorem cell_script (i j : Nat) (l : Line (User M)) :
    B.cell A Y i j l =
      ((univ.filter fun a ↦ Paths.Follows (A a)
        (edit (Y a) i ((B.pivot j).script false (none,∅) 0 l)) true).card : ℝ) / r := by
  unfold cell freq votes Paths.count
  rw [show (univ.filter fun a ↦ Paths.Follows (shift (Y a) i (A a))
        ((B.pivot j).script false (none,∅) 0 l) true) = _ from
    filter_congr fun a _ ↦ shift_follows (Y a) i (A a) _ true]

def replaceAll : Voters (User M) P n r :=
  fun a ↦ Copies.adapt (Y a) (A a)

theorem replaceAll_eq {d : Nat} (lim : ∀ a, (A a).Within d) :
    (fun a ↦ shift (Y a) d (A a)) = replaceAll A Y :=
  funext fun a ↦ shift_all _ _ (lim a)

theorem corners {d : Nat} (lim : ∀ a, (A a).Within d) (l : Line (User M))
    (h : l ∈ B.selected A (replaceAll A Y) E) :
    B.contrast A l - B.contrast (replaceAll A Y) l =
      (B.cell A Y 0 d l - B.cell A Y 0 0 l) - (B.cell A Y d d l - B.cell A Y d 0 l) := by
  have size : l.length ≤ d := by
    rcases mem_union.mp (mem_filter.mp h).1 with left|right
    · exact B.scripts_length A lim left
    exact B.scripts_length _ (fun a ↦ Copies.adapt_lim _ (lim a)) right
  simp only [cell,shift_zero,replaceAll_eq A Y lim,B.freq_zero,B.freq_all _ l size,contrast]

theorem gap_grid {d : Nat} (lim : ∀ a, (A a).Within d) :
    B.gap A (replaceAll A Y) E =
      ∑ l ∈ B.selected A (replaceAll A Y) E, ∑ i ∈ range d,
        ∑ j ∈ range d, box (B.cell A Y) i j l := by
  apply sum_congr rfl
  intro l hl
  exact (B.corners A Y E lim l hl).trans (telescoping _ d l).symm

end Board

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
