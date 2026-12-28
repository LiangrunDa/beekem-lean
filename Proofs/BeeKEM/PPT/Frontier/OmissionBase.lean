module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceFinal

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

namespace Omission

open Finset Classical

variable {M Q h : Nat}

def grants (hh : 0 < h) (e k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) : Prop :=
  ∃ j : Fin (Ranges.width M Q e),
    Covers ((Ranges.policy M Q e j.val).atLog t) hh k i t

def can (hh : 0 < h) (e k : Nat) (i : Wide.Slot Q) (t : Transcript (User M))
    (I : Finset Nat) : Prop :=
  grants hh e k i (ScreenLog.masked (Polar.mask _ k I) t)

noncomputable def column (C : Finset Nat → Prop) (R : Finset Nat) (f : Finset Nat → ℝ)
    (D : Finset Nat) : ℝ :=
  ∑ B ∈ D.powerset, (-1 : ℝ) ^ B.card *
    (if C ((R \ D) ∪ B) then f (R \ D) else 0)

noncomputable def total (C : Finset Nat → Prop) (R : Finset Nat) (f : Finset Nat → ℝ)
    (d : Nat) : ℝ :=
  ∑ n ∈ range (d+1), ∑ D ∈ R.powersetCard n, column C R f D

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
