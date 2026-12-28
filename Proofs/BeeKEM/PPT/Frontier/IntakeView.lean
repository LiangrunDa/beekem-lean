module

public import Proofs.BeeKEM.PPT.Frontier.IntakeMenu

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

namespace Menu
variable (Z : Menu P n m q h l l' I)

theorem order_initial (d : I) (a : Flex.Machine.Address) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h a = some u) (x : User m) :
    Z.order d a (Wide.code m q h (Wide.init x)) = Z.pick d u.index x := by
  simp only [order,hit]
  exact dite_eq_left x.isLt

theorem assigned_eq (d : I) (i : Fin (l*(q+1))) (x : User m) :
    Z.assigned d i (x.val+1) = Z.pick d i x := by
  simp [assigned,x.isLt]

theorem enc_view (d : I) (t : EncTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) :
    let x := (encSwap (Z.order d) t).2.2
    view (Z.pick d u.index) x.1.2.2 (scene x.1.1) = initial (scene t.2.2.1.1) := by
  funext a
  simp only [view,encSwap,scene,rename,initial,Wide.table,exchangeAlong,exchange,Function.comp_apply,
    Z.order_initial d t.1 u hit,Equiv.symm_apply_apply]
  cases Z.pick d u.index a <;> rfl

theorem key_view (d : I) (t : KeyTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) (y : OneKey.Meter.Input P) :
    let x := (keySwap (Z.order d) t).2.2
    let pool := Flex.tail (OneKey.Meter.peer t.2.1 x y)
    view (Z.pick d u.index) pool (scene x.1) =
      publicKeys t.2.2.1 t.2.1 y (Z.assigned d u.index t.2.1) := by
  funext a
  have ix : (Wide.code m q h (Wide.init a)).succ.val = a.val + 1 := rfl
  simp only [view,keySwap,scene,rename,initial,Wide.table,exchangeAlongSucc,exchangeSucc,
    Function.comp_apply, Flex.tail,OneKey.Meter.peer,Fin.cons_succ,ix,
    Z.order_initial d t.1 u hit,Equiv.symm_apply_apply,publicKeys]
  by_cases eq : a.val+1 = t.2.1
  · simp only [← eq,Z.assigned_eq,ite_true,decide_true,Bool.and_true]
    cases Z.pick d u.index a <;> rfl
  simp only [ite_eq_right eq, decide_eq_false eq,Bool.and_false]
  cases Z.pick d u.index a <;> rfl

theorem peer_zero (d : I) (t : KeyTape P n m q h) (y : OneKey.Meter.Input P) :
    OneKey.Meter.peer t.2.1 (keySwap (Z.order d) t).2.2 y 0 =
      OneKey.Meter.peer t.2.1 t.2.2 y 0 := by
  simp only [OneKey.Meter.peer,keySwap,exchangeAlongSucc,exchangeSucc,Fin.cons_zero]

end Menu

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
