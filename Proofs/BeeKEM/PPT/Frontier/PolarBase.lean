module

public import Proofs.BeeKEM.PPT.Frontier.CensusFinal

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

namespace Polar

variable {U Ω : Type} {P : Suite} {n M Q h : Nat}

open IdealSecret SingleChallenge
open Agreement

def mask (U : Type) (k : Nat) (I : Finset Nat) : Veil.Plan U :=
  fun a _ ↦ ⟨if a ∈ I then k else 0, 0⟩

def slots : List (Query U) → List Nat
  | [] => []
  | .challenge _ _ o :: l => (o-1) :: slots l
  | _ :: l => slots l

def Agrees (p v : ReadTree.Policy (Bits n)) (j : Nat) (l : List (Query U)) : Prop :=
  ∀ a i, (slots l)[a]? = some i → ∀ x, p i (j+a) x = v i (j+a) x

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
