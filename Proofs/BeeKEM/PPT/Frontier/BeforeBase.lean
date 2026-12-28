module

public import Proofs.BeeKEM.PPT.Frontier.PilotFinal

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

namespace Before

variable {U : Type}

def quiet : Query U → Bool
  | .update _ i => decide (i = 0)
  | _ => true

def early (t : Transcript U) := t.log.takeWhile quiet
def late (t : Transcript U) := t.log.dropWhile quiet

def read : Query U → Bool
  | .compromise .. => true
  | _ => false

def later (t : Transcript U) := (late t).countP read

variable {M Q : Nat}

def visit (Q : Nat) (qs : List (Query (User M))) : Finset (Neighborhood.Coord M Q) :=
  (qs.filterMap fun e ↦ match e with
    | .compromise x _ => some (Sum.inl x)
    | _ => none).toFinset

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
