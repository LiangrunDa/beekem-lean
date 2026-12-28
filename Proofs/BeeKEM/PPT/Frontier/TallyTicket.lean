module

public import Proofs.BeeKEM.PPT.Frontier.TallyBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

open Copies

namespace Tally

open Cslib Turing.MultiTapeTM
open Sampler.Bucket (half)

abbrev Reader := ((Nat × Nat) × Word) × Word → Bool

def Efficient (f : Reader) : Prop :=
  ComputableInPolyTime f
    (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool

def offsetBits (m q : Nat → Nat) (z : Nat) := Nat.clog 2 (Copies.seats (m z) (q z)+1)

def width (m q N : Nat → Nat) : Nat → Nat :=
  Extra.width (fun _ ↦ 1) (Extra.width (offsetBits m q) N)

def ticket (m q N : Nat → Nat) (z : Nat) (b : Fin 2)
    (a : Fin (half (Copies.seats (m z) (q z)))) (t : Fin (count N z)) :
    Fin (count (width m q N) z) :=
  Extra.join (fun _ ↦ 1) (Extra.width (offsetBits m q) N) z
    (b,Extra.join (offsetBits m q) N z (a,t))

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
