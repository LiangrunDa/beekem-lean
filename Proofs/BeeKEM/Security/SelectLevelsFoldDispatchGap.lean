module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDispatchRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

variable (C : Policy m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    (e : P.SK ↪ Bits n) (B : Player P n m)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include independent

theorem flex_gap :
    flexGap C depth test hh fill k pad i j b A enc S =
      ∑ x : Rows q,
        Fold.flexGap (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc S := by
  let J := Fold.source (P := P) m n h j depth
  let R := Plain.supply S n m q h
  have merged : J.flexProb (flex C depth test hh fill k pad i j b A enc) R 0 -
      J.flexProb (flex C depth test hh fill k pad i j b A enc) R (min h J.depth) =
        flexGap C depth test hh fill k pad i j b A enc S :=
    J.flex_signed _ R independent
  rw [← merged,flex_rate,flex_rate,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact J.flex_signed (Fold.flex (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc)
    R independent

theorem raw_gap :
    rawGap C depth test hh fill k pad i j b e B S =
      ∑ x : Rows q,
        Fold.rawGap (C.mask x) depth (ballot C test k x) hh fill k pad i j b e B S := by
  let J := Fold.source (P := P) m n h j depth
  let R := Plain.supply S n m q h
  have merged : J.rawProb (raw C depth test hh fill k pad i j b e B) R 0 -
      J.rawProb (raw C depth test hh fill k pad i j b e B) R (min h J.depth) =
        rawGap C depth test hh fill k pad i j b e B S :=
    J.raw_signed _ R independent (raw_aligned C depth test hh fill k pad i j b e B)
  rw [← merged,raw_rate,raw_rate,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact J.raw_signed (Fold.raw (C.mask x) depth (ballot C test k x) hh fill k pad i j b e B)
    R independent (Fold.raw_aligned _ _ _ _ _ _ _ _ _ _ _ _)

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
