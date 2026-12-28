module

public import Proofs.BeeKEM.PPT.Frontier.PolarBase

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

namespace Polar

variable {U Ω : Type} {P : Suite} {n M Q h : Nat}

open IdealSecret SingleChallenge
open Agreement

def use (l : List (Query U)) (c j : Nat) : Bool := decide (c ≤ ((slots l)[j]?).getD 0)

def tape (l : List (Query U)) (t : Nat → Bits n) (j : Nat) : Bits n :=
  t (((slots l)[j]?).getD 0)

theorem along (l : List (Query U)) (c : Nat) (t : Nat → Bits n) :
    Agrees (ReadTree.cut c t) (Controller.schedule (use l c) (tape l t)) 0 l := by
  intro a i ok x
  simp only [ReadTree.cut,Controller.schedule,use,tape,Nat.zero_add,ok,Option.getD_some,
    decide_eq_true_eq]
  split
  · rename_i lt
    rw [ite_eq_right (not_le.mpr lt)]
  rename_i high
  rw [ite_eq_left (not_lt.mp high)]

theorem along_same {l r : List (Query U)} (eq : slots l = slots r) (c : Nat) (t : Nat → Bits n) :
    Agrees (ReadTree.cut c t) (Controller.schedule (use l c) (tape l t)) 0 r := by
  intro a i ok
  rw [← eq] at ok
  exact along l c t a i ok

variable [DecidableEq U]

theorem sampled (D : Data U Ω P n) (F : Transform Ω n) (k : Nat)
    (A : Veil.Player U P n) (x : Ω) (w : Nat → Bool) (t : Nat → Bits n) :
    Screen.view D F k A x (Controller.schedule w t) =
      Public.visible ((D.derived F).game.run A k w (x,t)) := by
  rw [D.derived_tree]
  rfl

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
