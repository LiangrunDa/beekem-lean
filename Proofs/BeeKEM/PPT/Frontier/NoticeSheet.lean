module

public import Proofs.BeeKEM.PPT.Frontier.NoticePoint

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

section

variable {P : Suite} {n m q h t L : Nat} {σ I : Type}
    (f : Fin t → Wide.Slot q → (Wide.Slot q → P.PK) → I)
    (G : Fin t → Wide.Slot q → I → Listing m q L) (hh : 0 < h)
    (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Fin t → Tagged P m n q σ) (pad : Bits n)

def depth (h : Nat) (r : Fin (L*(h+1))) : Nat :=
  (finProdFinEquiv.symm r : Fin L × Fin (h+1)).2.val

def site (x : Fin (rows t q (L*(h+1)))) (j : Wide.Slot q) : Levels.Meter.Place m q :=
  (⟨fun _ ↦ false,fun _ ↦ depth h (splitRow x).2.2⟩,j)

def cell (x : Fin (rows t q (L*(h+1)))) (j : Wide.Slot q) (b : Bool) :=
  let (a,i,r) := splitRow x
  let J := fun d ↦ (G a i d).expand h
  delivery (f a i) (fun d ↦ (J d).policy r) (depth h r)
    (fun d ↦ (J d).test r) hh fill k pad i j (direction i j b) (select (A a)) enc

def sheet : FlexSheet P n m q h (rows t q (L*(h+1))) where
  site := site
  cell := cell f G hh enc fill k A pad
  device x b :=
    let v := (finProdFinEquiv.symm x : Fin (rows t q (L*(h+1))) × Wide.Slot q)
    let a := (splitRow v.1).1
    let i := (splitRow v.1).2.1
    let r := (splitRow v.1).2.2
    let j := v.2
    { run := fun ps w pk vs out ↦
        let d := f a i (Function.update (Derived.tags w.1.1.1) j pk)
        let J := (G a i d).expand h
        let cache := Cost.Path.table fun l ↦ (⟨enc (out l),4⟩ : Cost.Tick _)
        let val := Adaptive.Eval.compute (depth h r) (Moving.routine J r)
          hh (derived enc) fill k (A a) pad i j (direction i j b) ps w pk vs cache.value
        ⟨val.value, val.steps + cache.steps + 8⟩
      correct := by
        intro ps w pk vs out
        simp only [Cost.Path.table_value,Adaptive.Eval.compute_value]
        rfl }

end

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

def branch (G : Moving.Plans m q L (Extra.width r s)) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (d : Fin (2 ^ s z)) :=
  G z k (Extra.join r s z (a,d)) i

def plan (Y : Signal P q r s) (G : Moving.Plans m q L (Extra.width r s))
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) :
    FlexSheets P bits m q h (rowCount q (size L h) r) :=
  fun z k ↦ sheet (Y z k) (branch G z k) (hh z) (S.enc z) (S.fill z) k
    (fun a ↦ fix T a.val z) (S.pad z)

def tests (Y : Signal P q r s) (G : Moving.Plans m q L (Extra.width r s))
    (S : Setup P bits) (U : Nat → Phase.Private.Tagged P bits m q σ r) :
    FlexSheets P bits m q H (rowCount q N r) :=
  fun z k ↦ plan Y G pos S (U (Oracle.RandomBits.clipped q z k)) z k

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
