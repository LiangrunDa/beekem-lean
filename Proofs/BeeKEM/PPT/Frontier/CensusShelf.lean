module

public import Proofs.BeeKEM.PPT.Frontier.CensusBase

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

abbrev Shelf (P : Nat → Suite) (m q r : Nat → Nat) :=
  ∀ z, Fin (count r z) → Copies.Bank (P z) (m z) (q z)

def Fast (S : Setup P bits) (Y : Shelf P m q r) : Prop :=
  ∃ f : Nat × Word → Word, ComputableInPolyTime f (encProd encUnary encBits) encBits ∧
    ∀ z (a : Fin (count r z)), f (z,toss a) = Copies.encode S z (Y z a)

def blank (S : Setup P bits) (m q r : Nat → Nat) : Shelf P m q r :=
  fun z _ _ ↦ S.fill z

def change (Y : Shelf P m q r) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q σ r :=
  fun z a ↦
    let c := T z a
    {c with value := fun ids ↦
      let d := c.value ids
      {d with value := Copies.actor (Y z a) d.value}}

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
