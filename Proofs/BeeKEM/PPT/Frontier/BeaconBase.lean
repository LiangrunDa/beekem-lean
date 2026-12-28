module

public import Proofs.BeeKEM.PPT.Frontier.RangesFinal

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

variable {U : Type} {M : Nat}

def Visited (t : Transcript U) (u : U) := ∃ s, Query.compromise u s ∈ Before.early t

open Classical in
noncomputable def free (t : Transcript (User M)) (u : User M) : Bool :=
  decide (¬ Visited t u)

theorem free_iff (t : Transcript (User M)) (u : User M) :
    free t u = true ↔ ¬ Visited t u := by simp [free]

theorem off_iff (t : Transcript (User M)) (u : User M) :
    free t u = false ↔ Visited t u := by rw [← Bool.not_eq_true,free_iff,not_not]

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
