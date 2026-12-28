module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMass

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

def source (m n h : Nat) (j : Slot q) (depth : Nat) :
    Boundary.Source P (Plain.Reserve P n m q h) h (count m q h) :=
  rowSource ⟨fun _ ↦ false,fun _ ↦ depth⟩ j

theorem source_eq (M : Profile m q) (j : Slot q) (d : M.keep j = depth) :
    source (P := P) m n h j depth = rowSource M j := by
  subst depth
  rfl

def flex : Flex.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe pool w aux vs d :=
    output F depth test hh (derived enc) fill k pad i j b pool w aux
      (A (Function.update (Derived.tags w.1.1.1) j aux)) vs (enc ∘ d)

def raw : Raw.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  encode := e
  fill := fill
  observe pool w vs d :=
    output F depth test hh (plain e) fill k pad i j b pool w (Derived.tags w.1.1.1 j) B vs d

theorem flex_sum (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → P.DK) :
    bit ((flex F depth test hh fill k pad i j b A enc).observe pool w aux vs d) =
      ∑ c : Code F h, if c.profile.keep j = depth then
        bit ((flexCell c.profile (score test hh i c) hh fill k A pad i j b enc).observe
          pool w aux vs d) else 0 :=
  output_sum test hh i F (derived enc) fill k pad j b depth pool w aux
    (A (Function.update (Derived.tags w.1.1.1) j aux)) vs (enc ∘ d)

theorem raw_sum (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (vs : Fin h → Version P) (d : Fin h → Bits n) :
    bit ((raw F depth test hh fill k pad i j b e B).observe pool w vs d) =
      ∑ c : Code F h, if c.profile.keep j = depth then
        bit ((rawCell c.profile (score test hh i c) hh e fill k B pad i j b).observe
          pool w vs d) else 0 :=
  output_sum test hh i F (plain e) fill k pad j b depth pool w (Derived.tags w.1.1.1 j) B vs d

theorem raw_aligned : (raw F depth test hh fill k pad i j b e B).Aligned := by
  intro l pool w vs us p r foc before except
  apply (paired_iff ..).mpr
  simp only [raw_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases same : c.profile.keep j = depth
  · simp only [ite_eq_left same]
    exact (paired_iff ..).mp (aligned c.profile (score test hh i c) hh e fill k B pad i j b
      l pool w vs us p r foc before except)
  simp only [ite_eq_right same]

theorem flex_run_sum (cut : Nat) (w : FlexTrial P n m q h) :
    bit ((flex F depth test hh fill k pad i j b A enc).run cut w) =
      ∑ c : Code F h, if c.profile.keep j = depth then
        bit ((flexCell c.profile (score test hh i c) hh fill k A pad i j b enc).run cut w) else 0 :=
  flex_sum F depth test hh fill k pad i j b A enc _ _ _ _ _

theorem raw_run_sum (cut : Nat) (w : Plain.Trial P n m q h) :
    bit ((raw F depth test hh fill k pad i j b e B).run cut w) =
      ∑ c : Code F h, if c.profile.keep j = depth then
        bit ((rawCell c.profile (score test hh i c) hh e fill k B pad i j b).run cut w) else 0 :=
  raw_sum F depth test hh fill k pad i j b e B _ _ _ _

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
