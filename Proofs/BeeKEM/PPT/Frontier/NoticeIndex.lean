module

public import Proofs.BeeKEM.PPT.Frontier.NoticeSheet
public import Proofs.BeeKEM.PPT.Frontier.NoticeTape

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

namespace Notice

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

def frameAt (m q L r : Nat → Nat) : Moving.Plans m q L r :=
  fun _ _ _ _ ↦ {
    policy := fun _ ↦ ⟨fun _ ↦ false,fun _ _ ↦ false,fun _ _ _ _ ↦ rfl⟩
    test := fun _ _ ↦ false }

def layout (p : Inputs S W m q r) (l : ComputableInPolyTime L encUnary encUnary) :
    Moving.Printed (frameAt m q L r) where
  count := l
  initial x := bitTab (m x.1.1.1.1+1) (fun _ ↦ false)
  initTime := by
    have z := (ComputableInPolyTime.fst cardEncoding encUnary).fst'.fst'.fst'
    exact bitTab_time (f := fun _ _ ↦ false) (unary_add' (p.size.members.comp z) (.const 1))
      (.const false)
  initValue := fun _ _ ↦ bitTab_value (fun _ ↦ rfl)
  read x := bitTab (q x.1.1.1.1.1+1) (fun _ ↦ false)
  readTime := by
    have z := (ComputableInPolyTime.fst Moving.labelEnc encBits).fst'.fst'.fst'.fst'
    exact bitTab_time (f := fun _ _ ↦ false) (unary_add' (p.size.queries.comp z) (.const 1))
      (.const false)
  readValue := fun _ _ _ _ ↦ bitTab_value (fun _ ↦ rfl)
  test := fun _ ↦ false
  testTime := .const false
  testValue := fun _ _ _ _ ↦ rfl

def wider (p : Inputs S W m q r) (u : Prints W m Y) : Inputs S W m q (Extra.width r s) :=
  ⟨{p.size with privateBits := unary_add' p.size.privateBits u.width},
    p.program,p.good,p.coin⟩

def boxes (b : Boxes p) (u : Prints W m Y) : Boxes (wider p u) := ⟨b.encrypt,b.time,b.ok⟩

theorem locations (p : Inputs S W m q r) (Y : Signal P q r s) (v : Moving.Printed G) :
    Layers.Locates q (rowCount q N r) (fun z k ↦ (tests Y G S U z k).places) :=
  Moving.locations p (layout p v.count)

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
