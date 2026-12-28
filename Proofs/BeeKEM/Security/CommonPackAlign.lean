module

public import Proofs.BeeKEM.Security.CommonPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Public.Layer

theorem rectangle (a b c d : Bool) :
    Paired a b c d ↔ bit a + bit d = bit b + bit c := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Paired,bit]

def Aligned (F : Test P n m q h L) : Prop :=
  ∀ j b i pool side tags l vs us a d,
    (∀ r, (vs r).focus = (us r).focus) → (∀ r : Fin h, r < l → vs r = us r) →
    (∀ r, r ≠ l → a r = d r) →
    Paired (F j b i ⟨pool,side,tags,vs,a⟩) (F j b i ⟨pool,side,tags,vs,d⟩)
      (F j b i ⟨pool,side,tags,us,a⟩) (F j b i ⟨pool,side,tags,us,d⟩)

theorem Complete.aligned {R : Decoder P n m q h L B} {F : Test P n m q h L}
    (yes : Complete R F) (ok : Aligned F) : Aligned (run R F) := by
  intro j b i pool side tags l vs us a d foc early except
  rw [rectangle]
  simp only [group_sum _ _ _ _ _ _ yes, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases g : R.group j b r = i
  · simp only [g,ite_true]
    exact (rectangle ..).mp (ok j b r pool side tags l vs us a d foc early except)
  · simp only [ite_eq_right g]

theorem active_aligned (J : Design m q k L M) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) :
    Aligned (active J hh (plain e) fill A pad) := by
  intro j b i pool side tags l vs us a d foc early except
  by_cases g : (J.mask i).row j = true
  · have eq := Common.aligned (cell J i) hh e fill k (A tags) pad j b
      l pool side vs us a d foc early except
    simpa only [Common.rawCells,cell,g,ite_true,active,Bool.true_and,Paired] using eq
  · simp only [active,Bool.eq_false_iff.mpr g,Bool.false_and,Paired,or_self,and_self]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
