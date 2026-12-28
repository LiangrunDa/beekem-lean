module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSource

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

structure Fast {P : Nat → Suite} {m q r s : Nat → Nat} (W : Wire P) (Y : Signal P m q r s) where
  width : ComputableInPolyTime s encUnary encUnary
  read : Card × Word × Word → Word
  time : ComputableInPolyTime read (encProd cardEncoding (encProd encBits encBits)) encBits
  value : ∀ (t : Seat m q r) (ids : Wide.Slot (q t.z) → (P t.z).PK)
      (pk : User (m t.z) → (P t.z).PK),
    read (card t,publicCode W t.z ids,publicCode W t.z pk) =
      toss (r := s) (z := t.z) (Y t.z t.k t.a t.i ids pk)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

local notation "rows₀" => rowCount q N r
local notation "rows₁" => rowCount q N (Extra.width r s)
local notation "R" => Layers.width rows₀ q
local notation "R₁" => Layers.width rows₁ q

abbrev Location := (Nat × Nat) × Nat
def locEncoding := encProd (encProd encUnary encUnary) encNat

def readCell (q r L : Nat → Nat) (x : Location) :=
  decode q r (Moving.size L (Varying.height q)) ((x.1,x.2,false),[])

theorem readCell_time (p : Inputs S W m q r) (u : Moving.Printed G) :
    ComputableInPolyTime (readCell q r L) locEncoding cellEnc := by
  have pair := ComputableInPolyTime.fst (encProd encUnary encUnary) encNat
  have num := ComputableInPolyTime.snd (encProd encUnary encUnary) encNat
  exact (Moving.decoded p (Notice.layout p u.count)).comp
    ((pair.prod (num.prod (.const false))).prod (.const []))

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
