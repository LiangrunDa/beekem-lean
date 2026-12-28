module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCompute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Fold (bit paired_iff)

variable (C : Policy m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    (e : P.SK ↪ Bits n) (B : Player P n m)

def flex : Flex.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe pool w aux vs d :=
    output C depth test hh (derived enc) fill k pad i j b pool w aux
      (A (Function.update (Derived.tags w.1.1.1) j aux)) vs (enc ∘ d)

def raw : Raw.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  encode := e
  fill := fill
  observe pool w vs d :=
    output C depth test hh (plain e) fill k pad i j b pool w (Derived.tags w.1.1.1 j) B vs d

theorem flex_sum (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → P.DK) :
    bit ((flex C depth test hh fill k pad i j b A enc).observe pool w aux vs d) =
      ∑ x : Rows q,
        bit ((Fold.flex (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc).observe
          pool w aux vs d) :=
  output_sum C depth test hh (derived enc) fill k pad i j b pool w aux
    (A (Function.update (Derived.tags w.1.1.1) j aux)) vs (enc ∘ d)

theorem raw_sum (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (vs : Fin h → Version P) (d : Fin h → Bits n) :
    bit ((raw C depth test hh fill k pad i j b e B).observe pool w vs d) =
      ∑ x : Rows q,
        bit ((Fold.raw (C.mask x) depth (ballot C test k x) hh fill k pad i j b e B).observe
          pool w vs d) :=
  output_sum C depth test hh (plain e) fill k pad i j b pool w (Derived.tags w.1.1.1 j) B vs d

theorem raw_aligned : (raw C depth test hh fill k pad i j b e B).Aligned := by
  intro l pool w vs us p r foc before except
  apply (paired_iff ..).mpr
  simp only [raw_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (paired_iff ..).mp (Fold.raw_aligned (C.mask x) depth (ballot C test k x) hh fill k pad i j b e B
    l pool w vs us p r foc before except)

theorem flex_run_sum (cut : Nat) (w : FlexTrial P n m q h) :
    bit ((flex C depth test hh fill k pad i j b A enc).run cut w) =
      ∑ x : Rows q,
        bit ((Fold.flex (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc).run cut w) :=
  flex_sum C depth test hh fill k pad i j b A enc _ _ _ _ _

theorem raw_run_sum (cut : Nat) (w : Plain.Trial P n m q h) :
    bit ((raw C depth test hh fill k pad i j b e B).run cut w) =
      ∑ x : Rows q,
        bit ((Fold.raw (C.mask x) depth (ballot C test k x) hh fill k pad i j b e B).run cut w) :=
  raw_sum C depth test hh fill k pad i j b e B _ _ _ _

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
