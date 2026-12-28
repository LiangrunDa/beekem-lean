module

public import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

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

abbrev Signal (P : Nat → Suite) (q r s : Nat → Nat) :=
  ∀ z, Nat → Fin (Phase.Private.count r z) → Wide.Slot (q z) →
    (Wide.Slot (q z) → (P z).PK) → Fin (2 ^ s z)

variable {P : Nat → Suite} {m q r s : Nat → Nat}

structure Prints (W : Wire P) (m : Nat → Nat) (Y : Signal P q r s) where
  width : ComputableInPolyTime s encUnary encUnary
  read : Card × Word → Word
  time : ComputableInPolyTime read (encProd cardEncoding encBits) encBits
  value : ∀ (t : Seat m q r) (ids : Wide.Slot (q t.z) → (P t.z).PK),
    read (card t,publicCode W t.z ids) =
      toss (Extra.join r s t.z (t.a,Y t.z t.k t.a t.i ids))

section

variable {V : Suite} {n M Q H L : Nat} {I : Type} [DecidableEq I]
    (f : (Wide.Slot Q → V.PK) → I)

def restrict (d : I) (A : Derived.Tagged V n M Q) : Derived.Tagged V n M Q :=
  fun ids ↦ if f ids = d then A ids else fun _ ↦ .stop false

theorem restrict_bound (d : I) {A : Derived.Tagged V n M Q}
    (bound : ∀ ids, Game.QueryBound (A ids) (Q+1)) :
    ∀ ids, Game.QueryBound (restrict f d A ids) (Q+1) := by
  intro ids
  unfold restrict
  split
  · exact bound _
  intro _
  simp [Strategy.Within]

omit [DecidableEq I] in
def delivery (C : I → Policy M Q) (depth : Nat) (test : I → Transcript (User M) → Bool)
    (hh : 0 < H) (fill : V.SK) (k : Nat) (pad : Bits n) (i j : Wide.Slot Q) (b : Bool)
    (A : Derived.Tagged V n M Q) (enc : V.DK → Bits n) :
    Flex.Delivery V (Plain.Reserve V n M Q H) n H (Wide.count M Q H) where
  fill := fill
  observe pool w aux vs d :=
    let a := f (Function.update (Derived.tags w.1.1.1) j aux)
    (Adaptive.flex (C a) depth (test a) hh fill k pad i j b A enc).observe pool w aux vs d

end

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
