module

public import Proofs.BeeKEM.PPT.Frontier.PorchFinal
public import Proofs.BeeKEM.PPT.Frontier.RankFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace After

open Levels
open Porch (breadth Visited codeMask)

open Phase.Private.Window
open Moving (size)

variable {M Q n h k : Nat} {i : Wide.Slot Q} {t : Transcript (User M)} {hh : 0 < h}

open Classical in
noncomputable def free (t : Transcript (User M)) (x : User M) : Bool :=
  decide (¬Visited t x)

theorem free_iff (t : Transcript (User M)) (x : User M) : free t x = true ↔ ¬Visited t x := by
  simp [free]

theorem busy_iff (t : Transcript (User M)) (x : User M) : free t x = false ↔ Visited t x := by
  simp [free]

noncomputable def rest (k : Nat) (t : Transcript (User M)) :=
  (LeafChoice.blocked k t).filter (fun u ↦ free t u = true)

noncomputable def price (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :=
  Separator.fee (Cuts.initial hh i t) (rest k t) * Cuts.rowCost hh k i t

def Fits (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) (d : Nat) :=
  Cuts.Full hh k i t ∧ price hh k i t ≤ d

def restrict (f : User M → Bool) (F : Mask M Q) : Mask M Q :=
  ⟨fun u ↦ f u && F.initial u,F.row⟩

open Classical in
noncomputable def probe (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M))
    (d : Nat) (j : Fin (2 ^ Ranking.width M Q)) : Bool :=
  decide (Fits hh k i t d ∧
    Ranking.clears (Cuts.initial hh i t) (rest k t) (Ranking.labels M Q j).1 ∧
    Ranking.clears (Cuts.old hh i t) (Cuts.held k i t) (Ranking.labels M Q j).2)

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
