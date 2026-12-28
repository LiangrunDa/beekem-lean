module

public import Proofs.BeeKEM.PPT.Frontier.NoticeBase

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

variable {P : Suite} {m n q h : Nat} {I : Type}
    (f : (Wide.Slot q → P.PK) → I)
    (C : I → Policy m q) (depth : Nat) (test : I → Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n) (i j : Wide.Slot q) (b : Bool)
    (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)

noncomputable def gap : ℝ :=
  let J := Fold.source (P := P) m n h j depth
  let D := delivery f C depth test hh fill k pad i j b A enc
  let μ := Flex.tapes (Plain.supply S n m q h) n h (Wide.count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l))))

variable {L : Nat} (G : I → Listing m q L) (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n)

noncomputable def axis (b : Bool) :=
  Adaptive.axisRate hh K e F k A i S
    (fun x t ↦ (G (f (Derived.tags x))).event hh k i x t) b

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
