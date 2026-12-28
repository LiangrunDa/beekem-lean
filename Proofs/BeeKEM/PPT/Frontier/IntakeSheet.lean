module

public import Proofs.BeeKEM.PPT.Frontier.IntakeActor
public import Proofs.BeeKEM.PPT.Frontier.IntakeObserve
public import Proofs.BeeKEM.PPT.Frontier.IntakeSplit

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

section

variable {P : Suite} {n m q h t L : Nat} {σ I : Type} [DecidableEq I]
    (f : Fin t → Wide.Slot q → Selector P m q I)
    (G : Fin t → Wide.Slot q → I → Listing m q L) (d : I) (hh : 0 < h)
    (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Fin t → Tagged P m n q σ) (pad : Bits n)

def cell (x : Fin (rows t q (L*(h+1)))) (j : Wide.Slot q) (b : Bool) :=
  let (a,i,r) := splitRow x
  let J := (G a i d).expand h
  Adaptive.flex (J.policy r) (J.depth r) (J.test r) hh fill k pad i j
    (direction i j b) (restrict (f a i) d (select (A a))) enc

def sheet : FlexSheet P n m q h (rows t q (L*(h+1))) where
  site := Notice.site
  cell := cell f G d hh enc fill k A pad
  device x b :=
    let v := (finProdFinEquiv.symm x : Fin (rows t q (L*(h+1))) × Wide.Slot q)
    let a := (splitRow v.1).1
    let i := (splitRow v.1).2.1
    let r := (splitRow v.1).2.2
    let j := v.2
    let J := (G a i d).expand h
    { run := fun ps w pk vs out ↦
        let cache := Cost.Path.table fun l ↦ (⟨enc (out l),4⟩ : Cost.Tick _)
        let val := Adaptive.Eval.compute (J.depth r) (Moving.routine J r)
          hh (derived enc) fill k (gate (f a i) d (A a)) pad i j (direction i j b) ps w pk vs cache.value
        ⟨val.value, val.steps + cache.steps + 8⟩
      correct := by
        intro ps w pk vs out
        simp only [Cost.Path.table_value,Adaptive.Eval.compute_value,select_gate]
        rfl }

end

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

def plan (Y : Signal P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (d : ∀ z, Fin (2 ^ s z))
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) :
    FlexSheets P bits m q h (rowCount q (size L h) r) :=
  fun z k ↦ sheet (Y z k) (Notice.branch G z k) (d z) (hh z) (S.enc z) (S.fill z) k
    (fun a ↦ fix T a.val z) (S.pad z)

def tests (Y : Signal P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (S : Setup P bits) (U : Nat → Phase.Private.Tagged P bits m q σ r)
    (d : ∀ z, Fin (2 ^ s z)) :
    FlexSheets P bits m q H (rowCount q N r) :=
  fun z k ↦ plan Y G d pos S (U (Oracle.RandomBits.clipped q z k)) z k

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
