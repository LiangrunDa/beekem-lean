module

public import Proofs.BeeKEM.PPT.Frontier.PolarFlags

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

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

variable {I J : Flags r}

namespace Tuples

def amount (q : Nat → Nat) (d : Nat) (z : Nat) := (q z+1)^d
def size (q : Nat → Nat) (d : Nat) (z : Nat) := Nat.clog 2 (amount q d z)
def digits (Q d j : Nat) (i : Fin d) : Nat := j / (Q+1)^i.val % (Q+1)
def select (Q d j : Nat) (B : Finset (Fin d)) : Finset Nat :=
  if j < (Q+1)^d ∧ StrictMono (digits Q d j) then B.image (digits Q d j) else ∅

def chosen (q r : Nat → Nat) (d : Nat) (B : Finset (Fin d)) :
    Flags (Extra.width r (size q d)) :=
  fun z a ↦ select (q z) d (Extra.unpack r (size q d) z a.val).2.val B

end Tuples

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
