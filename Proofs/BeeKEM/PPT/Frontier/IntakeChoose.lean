module

public import Proofs.BeeKEM.PPT.Frontier.IntakeView
public import Proofs.BeeKEM.PPT.Frontier.IntakeRedirect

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

theorem target_move {Q R : Nat} {a : Flex.Machine.Address} {u : Target Q h}
    (ok : target Q h a = some u) (ix : Fin R) :
    target R h (ix.val,a.2) = some ⟨ix,u.branch,u.layer⟩ := by
  unfold Flex.Machine.target at ok ⊢
  simp only [dite_eq_left ix.isLt]
  split at ok
  · split at ok
    · rename_i low
      rw [dite_eq_left low]
      split at ok
      · rename_i short
        cases ok
        exact dite_eq_left short
      · rename_i long
        cases ok
        exact dite_eq_right long
    contradiction
  contradiction

theorem target_bound {Q : Nat} {a : Flex.Machine.Address} {u : Target Q h}
    (ok : target Q h a = some u) : a.2 < 2*h := by
  unfold Flex.Machine.target at ok
  split at ok
  · split at ok
    · assumption
    contradiction
  contradiction

theorem key_eq (d : I) (t : KeyTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) (y : OneKey.Meter.Input P) :
    let x := (keySwap (Z.order d) t).2.2
    let p := OneKey.Meter.peer t.2.1 x y
    Z.choose u.index (Function.update (Derived.tags (scene x.1)) (Z.slot u.index) (p 0))
        (view (Z.pick d u.index) (Flex.tail p) (scene x.1)) =
      Z.keyLabel (Z.assigned d u.index t.2.1) u.index t y := by
  dsimp only
  rw [Z.key_view d t u hit y,Z.peer_zero d t y]
  rfl

theorem enc_eq (d : I) (t : EncTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) :
    let x := (encSwap (Z.order d) t).2.2
    let s := x.1.1
    Z.choose u.index (Function.update (Derived.tags (scene s)) (Z.slot u.index) s.1.1.1.1.1)
        (view (Z.pick d u.index) x.1.2.2 (scene s)) =
      Z.encLabel u.index t := by
  dsimp only
  rw [Z.enc_view d t u hit]
  rfl

end Menu

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
