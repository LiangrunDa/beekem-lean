module

public import Proofs.BeeKEM.PPT.Frontier.NoticeFinal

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

abbrev Selector (V : Suite) (m q : Nat) (I : Type) :=
  (Wide.Slot q → V.PK) → (User m → V.PK) → I

abbrev Signal (P : Nat → Suite) (m q r s : Nat → Nat) :=
  ∀ z, Nat → Fin (Phase.Private.count r z) → Wide.Slot (q z) →
    Selector (P z) (m z) (q z) (Fin (2 ^ s z))

variable {P : Suite} {m n q h : Nat} {I : Type}

def initial (x : Draw P m q h) (u : User m) := Wide.table x (Wide.init u)

def view (M : User m → Bool) (pool : Wide.Index m q h → P.PK) (x : Draw P m q h)
    (u : User m) : P.PK :=
  if M u then pool (Wide.code m q h (Wide.init u)) else initial x u

variable [DecidableEq I] (f : Selector P m q I) (d : I) (A : Derived.Tagged P n m q)

def restrict : Derived.Tagged P n m q :=
  fun ids answer ↦
    match answer with
    | .inl (.ready pk) => if f ids pk = d then A ids answer else .stop false
    | _ => .stop false

theorem restrict_bound (lim : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    ∀ ids, Game.QueryBound (restrict f d A ids) (q+1) := by
  intro ids answer
  unfold restrict
  split
  · split
    · exact lim _ _
    · simp [Strategy.Within]
  simp [Strategy.Within]

noncomputable def axis {L : Nat} (hh : 0 < h) (k : Nat) (i : Wide.Slot q)
    (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) (G : I → Listing m q L) (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n) (b : Bool) :=
  Adaptive.axisRate hh K e F k A i S
    (fun x t ↦ (G (f (Derived.tags x) (initial x))).event hh k i x t) b

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
