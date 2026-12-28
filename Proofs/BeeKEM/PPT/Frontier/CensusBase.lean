module

public import Proofs.BeeKEM.PPT.Frontier.BeaconFinal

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

variable {U : Type} {P : Suite} {n r : Nat}
abbrev Prompt (U : Type) (P : Suite) (n : Nat) := Controller.Reply n (Live.Reply U P)
abbrev Voters (U : Type) (P : Suite) (n r : Nat) := Fin r → Strategy U (Prompt U P n)
abbrev Line (U : Type) := List (Request U)

structure Board (U : Type) (P : Suite) (n : Nat) where
  input : Public.Inputs U P
  output : Public.Root U P → Bits n
  policy : Bool → ReadTree.Policy (Bits n)
  window : Nat

namespace Board

variable [DecidableEq U] (B : Board U P n)

def play (b : Bool) (a : Strategy U (Prompt U P n)) : Transcript U :=
  Before.play B.output (B.policy b) B.input B.window (none,∅) 0 a

def script (b : Bool) (s : Public.State U P) (j : Nat) :
    Line U → Paths.Script U (Prompt U P n)
  | [] => []
  | r :: l =>
    let a := B.input.plain B.window s r
    (r,Before.response B.output (B.policy b) r j a) :: script b a.state (j+r.cost) l

def finish (s : Public.State U P) : Line U → Transcript U
  | [] => ⟨Public.graph s, [], true, false⟩
  | r :: l =>
    let a := B.input.plain B.window s r
    (finish a.state l).record r a

def route (b : Bool) (s : Public.State U P) (j : Nat) :
    Strategy U (Prompt U P n) → Line U × Bool
  | .stop g => ([],g)
  | .ask r next =>
    let a := B.input.plain B.window s r
    let y := Before.response B.output (B.policy b) r j a
    let t := route b a.state (j+r.cost) (next y)
    (r::t.1,t.2)

noncomputable def votes (A : Voters U P n r) (b : Bool) (l : Line U) : Nat :=
  Paths.count A (B.script b (none,∅) 0 l) true

end Board

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
