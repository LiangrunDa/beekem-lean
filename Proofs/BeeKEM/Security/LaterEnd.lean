module

public import Proofs.BeeKEM.Security.LaterRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Varying

variable (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n) (i : Slot q)

def lastEvent (b : Bool) : Set (Draw P m q h × FlexEnd.World P n q h) :=
  {w | execute hh fill k A enc pad i (book hh i w.1)
    (stage hh fill w.1 (i.val+1)) (Derived.tags w.1) (matrix w.1 w.2.1 (i.val+1)) w.2.2 b = true}

theorem toIndex_eq (x : Draw P m q h) (a : Grid P q h) :
    FlexEnd.value (U := User m) hh enc (matrix x a (i.val+1)) =
    FlexEnd.toIndex hh enc i (FlexEnd.value hh enc (raw x)) a := by
  funext p
  have cmp : (Repeated.slot q p.op).val < i.val + 1 ↔ Repeated.slot q p.op ≤ i :=
    Nat.lt_succ_iff
  simp only [FlexEnd.toIndex, FlexEnd.value, matrix, cmp]
  split <;> rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

section Row

variable [Countable P.DK] [MeasurableSingletonClass P.DK]

theorem last_at (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (x : Draw P m q h) :
    FlexEnd.worlds S.keys n q h (Prod.mk x ⁻¹' lastEvent hh fill k A enc pad i true) =
    FlexEnd.worlds S.keys n q h (Prod.mk x ⁻¹' lastEvent hh fill k A enc pad i false) := by
  let I := expose fill (book hh i x) (clip (stage hh fill x (i.val+1)))
  let B := monitor A i (book hh i x) (Derived.tags x)
  have limit : Game.QueryBound B (q+1) := Screen.queries _ (queries _)
  have eq := FlexEnd.position_measure S.keys hh pad enc uniformKey
    (fun tr ↦ Screen.judge k i.val tr = true) i (FlexEnd.value hh enc (raw x))
    (I.tree_once B k (fun _ ↦ pad)) (I.tree_all k limit)
  unfold lastEvent execute
  simpa only [Set.preimage_ofPred_eq, toIndex_eq, FlexEnd.At.play, I, B] using eq

end Row

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem prob_last (b : Bool) :
    prob hh fill k A enc pad i S (q+1) b = ((draws S m q h).prod
      (FlexEnd.worlds S.keys n q h)).real (lastEvent hh fill k A enc pad i b) := by
  let E := lastEvent hh fill k A enc pad i b
  have pre : {w | full hh fill k A enc pad i (q+1) b w = true} =
      (fun w : Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := by
    ext w
    rw [Set.mem_ofPred_eq, full, min_eq_right (by have := i.isLt; omega)]
    rfl
  rw [prob, pre]
  exact (project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem last (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    diff (prob hh fill k A enc pad i S (q+1)) = 0 := by
  rw [diff, prob_last, prob_last, sub_eq_zero, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (lastEvent hh fill k A enc pad i true)).measurableSet,
    Measure.prod_apply (Set.to_countable (lastEvent hh fill k A enc pad i false)).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ (last_at hh fill k A enc pad i S uniformKey queries))

end Proofs.BeeKEM.Security.Live.Wide.Later
