module

public import Proofs.BeeKEM.PPT.Frontier.BeaconBase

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

namespace Beacon

variable {M Q h k d : Nat} {t : Transcript (User M)} {hh : 0 < h} {i : Wide.Slot Q}

open Finset

noncomputable def owed (Q k : Nat) (t : Transcript (User M)) (u : User M) : Finset Nat :=
  (RunBook.forbidden Q k t u).filter fun r ↦ r ≠ 0 ∨ free t u = true

noncomputable def price (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :=
  RunBook.cost (Turns.want hh i t) (owed Q k t)

def counters (t : Transcript (User M)) :=
  (Scan.leaks (Before.late t)).toFinset.image fun p ↦ (p.1,Timing.counter t.log p.2 p.1)

noncomputable def users (Q k : Nat) (t : Transcript (User M)) : Finset (User M) :=
  Finset.univ.filter fun u ↦ (owed Q k t u).Nonempty

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
