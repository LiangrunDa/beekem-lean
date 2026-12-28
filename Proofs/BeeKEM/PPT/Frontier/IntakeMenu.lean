module

public import Proofs.BeeKEM.PPT.Frontier.IntakeShuffle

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

open Levels.Meter
open Flex.Machine (target Target)
open Fold (bit)
variable {P : Suite} {n m q h l l' : Nat} {I : Type}
local notation "N" => Wide.count m q h
local notation "W" => Groups.FlexTape P n m q h

structure Menu (P : Suite) (n m q h l l' : Nat) (I : Type) where
  small : I → FlexSheet P n m q h l
  wide : FlexSheet P n m q h l'
  choose : Fin (l*(q+1)) → Selector P m q I
  slot : Fin (l*(q+1)) → Wide.Slot q
  pick : I → Fin (l*(q+1)) → User m → Bool
  send : I → Fin (l*(q+1)) → Fin (l'*(q+1))

namespace Menu

variable (Z : Menu P n m q h l l' I)

def Correct [DecidableEq I] : Prop :=
  ∀ d x b,
    let L := combine (Z.small d).cell x b
    let R := combine Z.wide.cell (Z.send d x) b
    (Z.small d).places x = Z.wide.places (Z.send d x) ∧ L.fill = R.fill ∧
      ∀ ps w aux vs out, L.observe ps w aux vs out =
        if Z.choose x (Function.update (Derived.tags w.1.1.1) (Z.slot x) aux)
          (view (Z.pick d x) ps w.1.1.1) = d then R.observe ps w aux vs out else false

def order (d : I) : Order m q h := fun a j ↦
  match target (l*(q+1)) h a with
  | none => false
  | some u => if ok : j.val < m+1 then Z.pick d u.index ⟨j.val,ok⟩ else false

def assigned (d : I) (x : Fin (l*(q+1))) (i : Nat) : Bool :=
  if ok : 1 ≤ i ∧ i-1 < m+1 then Z.pick d x ⟨i-1,ok.2⟩ else false

def publicKeys (s : W) (i : Nat) (y : OneKey.Meter.Input P) (b : Bool) (u : User m) :=
  if b && decide (u.val+1 = i) then y.recipient else initial (scene s) u

def keyLabel (b : Bool) (x : Fin (l*(q+1))) (t : KeyTape P n m q h)
    (y : OneKey.Meter.Input P) :=
  let p := OneKey.Meter.peer t.2.1 t.2.2 y
  Z.choose x (Function.update (Derived.tags (scene t.2.2.1)) (Z.slot x) (p 0))
    (publicKeys t.2.2.1 t.2.1 y b)

def encLabel (x : Fin (l*(q+1))) (t : EncTape P n m q h) :=
  let s := t.2.2.1.1
  Z.choose x (Function.update (Derived.tags (scene s)) (Z.slot x) s.1.1.1.1.1)
    (initial (scene s))

def keyTest (b : Bool) (t : KeyTape P n m q h) : Atomic.Key P := fun y ↦
  match target (l*(q+1)) h t.1 with
  | none => ⟨false,1⟩
  | some u =>
    let d := Z.keyLabel b u.index t y
    if Z.assigned d u.index t.2.1 = b then
      DerivedCode.request Z.wide.places Z.wide.device ((Z.send d u.index).val,t.1.2) t.2.1
        (keySwap (Z.order d) t).2.2 y
    else ⟨false,1⟩

def encTest (_ : Unit) (t : EncTape P n m q h) : Atomic.Cipher P :=
  match target (l*(q+1)) h t.1 with
  | none => ⟨.stop false,1⟩
  | some u =>
    let d := Z.encLabel u.index t
    DerivedCode.encrypt Z.wide.places Z.wide.device ((Z.send d u.index).val,t.1.2) t.2.1
      (encSwap (Z.order d) t).2.2

end Menu

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
