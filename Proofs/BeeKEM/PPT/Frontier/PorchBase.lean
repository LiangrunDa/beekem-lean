module

public import Proofs.BeeKEM.PPT.Frontier.IntakeFinal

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

namespace Porch

open Intake

open Phase.Private.Window
open Moving (size)

abbrev Survey (P : Nat → Suite) (m q r s : Nat → Nat) :=
  ∀ z, Nat → Fin (Phase.Private.count r z) → Wide.Slot (q z) →
    (Wide.Slot (q z) → (P z).PK) → (User (m z) → (P z).PK) →
    (User (m z) → (P z).SK) → Fin (2 ^ s z)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Survey P m q r s}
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

def projected (S : Setup P bits) (Y : Survey P m q r s) : Intake.Signal P m q r s :=
  fun z k a i ids pk ↦ Y z k a i ids pk (fun j ↦ (S.K z).sk (pk j))

def Safe (Y : Survey P m q r s) (G : Moving.Plans m q L (Extra.width r s)) : Prop :=
  ∀ z k a i ids pk sk sk' (u : User (m z)) (j : Fin (L z)),
    (∀ v, v ≠ u → sk v = sk' v) →
    let d := Y z k a i ids pk sk
    ((Notice.branch G z k a i d).policy j).initial u = true →
      Y z k a i ids pk sk' = d

theorem Safe.auto (ok : Safe Y G) : Safe Y (Moving.auto G) := ok

structure Efficient (S : Setup P bits) (W : Wire P) (Y : Survey P m q r s) where
  width : ComputableInPolyTime s encUnary encUnary
  read : Card × (Word × Word) × Word → Word
  time : ComputableInPolyTime read (encProd cardEncoding (encProd (encProd encBits encBits) encBits))
    encBits
  value : ∀ (t : Seat m q r) (ids : Wide.Slot (q t.z) → (P t.z).PK)
      (pk : User (m t.z) → (P t.z).PK) (sk : User (m t.z) → (P t.z).SK),
    read (card t,(publicCode W t.z ids,publicCode W t.z pk),arr fun j ↦ message S t.z (sk j)) =
      toss (r := s) (z := t.z) (Y t.z t.k t.a t.i ids pk sk)

def choose (L : Nat → Nat) (u : Efficient S W Y) (x : Location × (Word × Word) × Word) :=
  u.read ((readCell q r L x.1).1.1,x.2)

theorem choose_time (p : Inputs S W m q r) (v : Moving.Printed G) (u : Efficient S W Y) :
    ComputableInPolyTime (choose L u)
      (encProd locEncoding (encProd (encProd encBits encBits) encBits)) encBits := by
  let info := encProd (encProd encBits encBits) encBits
  have x := (readCell_time p v).comp (ComputableInPolyTime.fst locEncoding info)
  exact u.time.comp ((Moving.card_time.comp x).prod (ComputableInPolyTime.snd locEncoding info))

def selectAt (Y : Survey P m q r s) (z k : Nat) (x : Fin (R z)) :=
  let t := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
  let g := (splitRow t.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
  Y z k g.1 g.2.1

theorem choose_value (u : Efficient S W Y) (z k : Nat) (x : Fin (R z))
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK)
    (sk : User (m z) → (P z).SK) :
    choose L u (((z,k),x.val),(publicCode W z ids,publicCode W z pk),arr fun j ↦ message S z (sk j)) =
      toss (r := s) (z := z) (selectAt Y z k x ids pk sk) := by
  simp only [choose, readCell, decode_value (m := m) z k x false []]
  let t := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
  let g := (splitRow t.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
  exact u.value ⟨z,k,g.1,g.2.1,t.2,false⟩ ids pk sk

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
