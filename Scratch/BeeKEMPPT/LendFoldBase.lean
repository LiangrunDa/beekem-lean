module

public import Scratch.BeeKEMPPT.LendRate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels Levels.Online

variable {P : Suite} {n m q h : Nat}

variable (F B : Mask m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Wide.Slot q) (b : Bool) (A : Family P n m q) (enc : P.DK → Bits n)

def fold : Flex.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe pool w aux vs d :=
    (Fold.flex B depth test hh fill k pad i j b (A (funds F hh fill w.1.1.1)) enc).observe
      pool w aux vs d

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def foldGap : ℝ :=
  let J := Fold.source (P := P) m n h j depth
  let D := fold F B depth test hh fill k pad i j b A enc
  let μ := Flex.tapes (Plain.supply S n m q h) n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l))))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
