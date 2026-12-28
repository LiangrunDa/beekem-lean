module

public import Proofs.BeeKEM.PPT.Frontier.IntakePointer
public import Proofs.BeeKEM.PPT.Frontier.IntakeAssemble
public import Proofs.BeeKEM.PPT.Frontier.IntakeWide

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

open Flex.Machine (Target target)
abbrev KeyInput := ((Nat × Nat) × Word) × Word
abbrev EncInput := (Nat × Nat) × Word

def keyEncoding := encProd (encProd (encProd encUnary encUnary) encBits) encBits
def encEncoding := encProd (encProd encUnary encUnary) encBits
def resultEncoding := encProd encBool encBits

def GoodKey (b : Bool) (p : Inputs S W m q r) (u : Fast W Y) (v : Moving.Printed G)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (F : KeyInput → Bool × Word) : Prop :=
  ∀ z k (t : KeyTape (P z) (bits z) (m z) (q z) (H z)) (y : OneKey.Meter.Input (P z)),
    let Z := actual S Y G U z k
    let x := F (((z,k),Wire.keyInput S W frame z y),(keySource p (position p v)).code z t)
    match target (R z) (H z) t.1 with
    | none => x.1 = false
    | some a =>
      let d := Z.keyLabel b a.index t y
      x = (decide (Z.assigned d a.index t.2.1 = b),
        (keySource p (wide_position p u.width v)).code z
          (((Z.send d a.index).val,t.1.2),(keySwap (Z.order d) t).2))

def GoodEnc (p : Inputs S W m q r) (u : Fast W Y) (v : Moving.Printed G)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (F : EncInput → Bool × Word) : Prop :=
  ∀ z k (t : EncTape (P z) (bits z) (m z) (q z) (H z)),
    let Z := actual S Y G U z k
    let x := F ((z,k),(encSource p (position p v)).code z t)
    match target (R z) (H z) t.1 with
    | none => x.1 = false
    | some a =>
      let d := Z.encLabel a.index t
      x = (true,(p.encrypted (wide_position p u.width v) p.tagged).code z
        (((Z.send d a.index).val,t.1.2),(encSwap (Z.order d) t).2))

def keyNext (F : KeyInput → Bool × Word) (f : Step) : Step := fun x ↦
  let a := F x
  if a.1 then f (x.1,a.2) else false

def encNext (F : EncInput → Bool × Word) (f : Step) : Step := fun x ↦
  let a := F (x.1.1,x.2)
  if a.1 then f (x.1,a.2) else false

def encPair (F : EncInput → Bool × Word) (f : First) (pad : Nat → Word) : First := fun x ↦
  let a := F x
  if a.1 then f (x.1,a.2) else (pad x.1.1,pad x.1.1)

theorem keyNext_time {F : KeyInput → Bool × Word} {f : Step}
    (tf : ComputableInPolyTime F keyEncoding resultEncoding) (time : StepTime f) :
    StepTime (keyNext F f) := by
  have args := ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) encBits) encBits
  exact tf.fst'.ite (time.comp (args.prod tf.snd')) (.const false)

theorem encNext_time {F : EncInput → Bool × Word} {f : Step}
    (tf : ComputableInPolyTime F encEncoding resultEncoding) (time : StepTime f) :
    StepTime (encNext F f) := by
  let head := encProd (encProd encUnary encUnary) encBits
  have args := ComputableInPolyTime.fst head encBits
  have a := tf.comp (args.fst'.prod (ComputableInPolyTime.snd head encBits))
  exact a.fst'.ite (time.comp (args.prod a.snd')) (.const false)

theorem encPair_time {F : EncInput → Bool × Word} {f : First} {pad : Nat → Word}
    (tf : ComputableInPolyTime F encEncoding resultEncoding) (time : FirstTime f)
    (pk : ComputableInPolyTime pad encUnary encBits) :
    FirstTime (encPair F f pad) := by
  let head := encProd encUnary encUnary
  have args := ComputableInPolyTime.fst head encBits
  have p0 := pk.comp args.fst'
  exact tf.fst'.ite (time.comp (args.prod tf.snd')) (p0.prod p0)

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
