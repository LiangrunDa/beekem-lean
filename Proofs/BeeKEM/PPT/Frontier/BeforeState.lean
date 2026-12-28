module

public import Proofs.BeeKEM.PPT.Frontier.BeforeBase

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

variable {U : Type} {P : Suite} {n : Nat}

def empty : Option (Public.Group U P) → Prop
  | none => True
  | some g => ∀ j, g.net.isUpdate j = false

variable [DecidableEq U]

def plain (s : Option (Public.Group U P)) (r : Request U) : Bool :=
  match s,r with
  | some g,.update u => !((g.tree u).key u).isSome
  | _,_ => true

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
