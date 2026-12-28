module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

variable (F : Mask m q) (depth : Nat) (test : Transcript (User m) → Bool)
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
    flexGap F depth test hh fill k pad i j b A enc S =
      ∑ c : Code F h, if c.profile.keep j = depth then
        flexDelta c.profile (score test hh i c) hh fill k A pad i j b enc S else 0 := by
  let J := source (P := P) m n h j depth
  let R := Plain.supply S n m q h
  have merged : J.flexProb (flex F depth test hh fill k pad i j b A enc) R 0 -
      J.flexProb (flex F depth test hh fill k pad i j b A enc) R (min h J.depth) =
        flexGap F depth test hh fill k pad i j b A enc S :=
    J.flex_signed _ R independent
  rw [← merged,flex_rate,flex_rate,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases same : c.profile.keep j = depth
  · have eq : J = rowSource c.profile j := source_eq _ _ _ same
    rw [ite_eq_left same,ite_eq_left same,ite_eq_left same,eq]
    exact (rowSource c.profile j).flex_signed (flexCell c.profile (score test hh i c) hh fill k A pad i j b enc) R independent
  simp only [ite_eq_right same,sub_zero]

theorem flex_sum_gap :
    (∑ c : Code F h, flexDelta c.profile (score test hh i c) hh fill k A pad i j b enc S) =
      ∑ d : Fin (h+1), flexGap F d.val test hh fill k pad i j b A enc S := by
  simp only [flex_gap _ _ _ _ _ _ _ _ _ _ _ _ S independent]
  exact (sum_depth F j (fun c ↦ flexDelta c.profile (score test hh i c) hh fill k A pad i j b enc S)).symm

theorem raw_gap :
    rawGap F depth test hh fill k pad i j b e B S =
      ∑ c : Code F h, if c.profile.keep j = depth then
        rawDelta c.profile (score test hh i c) hh e fill k B pad i j b S else 0 := by
  let J := source (P := P) m n h j depth
  let R := Plain.supply S n m q h
  have merged : J.rawProb (raw F depth test hh fill k pad i j b e B) R 0 -
      J.rawProb (raw F depth test hh fill k pad i j b e B) R (min h J.depth) =
        rawGap F depth test hh fill k pad i j b e B S :=
    J.raw_signed _ R independent (raw_aligned F depth test hh fill k pad i j b e B)
  rw [← merged,raw_rate,raw_rate,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases same : c.profile.keep j = depth
  · have eq : J = rowSource c.profile j := source_eq _ _ _ same
    rw [ite_eq_left same,ite_eq_left same,ite_eq_left same,eq]
    exact (rowSource c.profile j).raw_signed (rawCell c.profile (score test hh i c) hh e fill k B pad i j b) R independent (aligned c.profile (score test hh i c) hh e fill k B pad i j b)
  simp only [ite_eq_right same,sub_zero]

theorem raw_sum_gap :
    (∑ c : Code F h, rawDelta c.profile (score test hh i c) hh e fill k B pad i j b S) =
      ∑ d : Fin (h+1), rawGap F d.val test hh fill k pad i j b e B S := by
  simp only [raw_gap _ _ _ _ _ _ _ _ _ _ _ _ S independent]
  exact (sum_depth F j (fun c ↦ rawDelta c.profile (score test hh i c) hh e fill k B pad i j b S)).symm

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
