module

public import Scratch.BeeKEMPPT.LendFoldBase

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

def dispatch : Flex.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe pool w aux vs d :=
    (Adaptive.flex C depth test hh fill k pad i j b (A (funds F hh fill w.1.1.1)) enc).observe
      pool w aux vs d

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def dispatchGap : ℝ :=
  let J := Fold.source (P := P) m n h j depth
  let D := dispatch F C depth test hh fill k pad i j b A enc
  let μ := Flex.tapes (Plain.supply S n m q h) n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l))))

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
