module

public import Proofs.BeeKEM.PPT.Frontier.MovingSheet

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

namespace Moving

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q L r}

abbrev Label := Card × Nat
def labelEnc := encProd cardEncoding encUnary
def reportEnc := encProd labelEnc encBits

def policy (G : Plans m q L r) (t : Seat m q r) (j : Fin (L t.z)) :=
  (G t.z t.k t.a t.i).policy j

structure Printed (G : Plans m q L r) where
  count : ComputableInPolyTime L encUnary encUnary
  initial : Label → Word
  initTime : ComputableInPolyTime initial labelEnc encBits
  initValue : ∀ (t : Seat m q r) (j : Fin (L t.z)),
    initial (card t,j.val) = List.ofFn (policy G t j).initial
  read : Label × Word → Word
  readTime : ComputableInPolyTime read reportEnc encBits
  readValue : ∀ (t : Seat m q r) (j : Fin (L t.z)) (x : Transcript (User (m t.z))),
    DagBound (q t.z) x.dag →
    read ((card t,j.val),reportCode (q t.z) x) = List.ofFn ((policy G t j).rows x)
  test : Label × Word → Bool
  testTime : ComputableInPolyTime test reportEnc encBool
  testValue : ∀ (t : Seat m q r) (j : Fin (L t.z)) (x : Transcript (User (m t.z))),
    DagBound (q t.z) x.dag →
    test ((card t,j.val),reportCode (q t.z) x) = (G t.z t.k t.a t.i).test j x

def Positive (G : Plans m q L r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i, (G z k a i).Positive

def Sound (G : Plans m q L r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i, (G z k a i).Sound k i ∧ (G z k a i).Unique

theorem Sound.positive (u : Sound G) : Positive G :=
  fun z k pos cap a i ↦ (G z k a i).positive k i (u z k pos cap a i).1

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
