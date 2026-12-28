module

public import Scratch.BeeKEMPPT.LendFold
public import Scratch.BeeKEMPPT.LendDispatchBase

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

namespace Lend

open Neighborhood (Coord Sub value)
open Copies (Bank bank)

variable {P : Suite} {n m q h : Nat}

open Adaptive

variable (F : Mask m q) (C : Policy m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Wide.Slot q) (b : Bool) (A : Family P n m q) (enc : P.DK → Bits n)

theorem run_sum (cut : Nat) (w : FlexTrial P n m q h) :
    Fold.bit ((dispatch F C depth test hh fill k pad i j b A enc).run cut w) =
      ∑ x : Rows q, Fold.bit ((fold F (C.mask x) depth (ballot C test k x) hh
        fill k pad i j b A enc).run cut w) := by
  have left := run_at (dispatch F C depth test hh fill k pad i j b A enc)
    (fun x ↦ Adaptive.flex C depth test hh fill k pad i j b (A (funds F hh fill x.1.1.1)) enc)
    (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) cut w
  have right (y : Rows q) :=
    run_at (fold F (C.mask y) depth (ballot C test k y) hh fill k pad i j b A enc)
      (fun x ↦ Fold.flex (C.mask y) depth (ballot C test k y) hh fill k pad i j b
        (A (funds F hh fill x.1.1.1)) enc)
      (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) cut w
  simp only [left,right]
  exact Adaptive.flex_run_sum C depth test hh fill k pad i j b
      (A (funds F hh fill w.1.1.1.2.1.1.1)) enc cut w

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (J : Boundary.Source P (Plain.Reserve P n m q h) h (count m q h))

theorem dispatch_rate (cut : Nat) :
    J.flexProb (dispatch F C depth test hh fill k pad i j b A enc) (Plain.supply S n m q h) cut =
      ∑ x : Rows q,
        J.flexProb (fold F (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc) (Plain.supply S n m q h) cut := by
  let _ : Countable (FlexTrial P n m q h) := Common.Route.flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := Common.Route.flexMeas
  exact add_mass (Flex.samples (Plain.supply S n m q h) n h (count m q h))
    (fun w ↦ (dispatch F C depth test hh fill k pad i j b A enc).run cut (J.load w))
    (fun (x : Rows q) w ↦ (fold F (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc).run cut (J.load w))
    (fun w ↦ run_sum F C depth test hh fill k pad i j b A enc cut (J.load w))

variable (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include independent

theorem dispatch_gap :
    dispatchGap F C depth test hh fill k pad i j b A enc S =
      ∑ x : Rows q,
        foldGap F (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc S := by
  let J := Fold.source (P := P) m n h j depth
  let R := Plain.supply S n m q h
  have merged : J.flexProb (dispatch F C depth test hh fill k pad i j b A enc) R 0 -
      J.flexProb (dispatch F C depth test hh fill k pad i j b A enc) R (min h J.depth) =
        dispatchGap F C depth test hh fill k pad i j b A enc S :=
    J.flex_signed _ R independent
  rw [← merged,dispatch_rate,dispatch_rate,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact J.flex_signed (fold F (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc)
    R independent

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
