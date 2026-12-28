module

public import Proofs.BeeKEM.Security.PlainRate
public import Proofs.BeeKEM.Security.LiveFlexBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Later (book expose)

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (pad : Bits n) (i : Slot q)

def lastEvent (b : Bool) : Set (Draw P m q h × FlexBits.World n q h) :=
  {w | execute hh fill k A pad i (book hh i w.1)
    (stage hh fill w.1 (i.val+1)) (matrix e w.1 w.2.1 (i.val+1)) w.2.2 b = true}

theorem toIndex_eq (x : Draw P m q h) (a : Grid n q h) :
    FlexBits.value (U := User m) (P := P) hh (matrix e x a (i.val+1)) =
    FlexBits.toIndex hh i (FlexBits.value hh (raw e x)) a := by
  funext p
  have cmp : (Repeated.slot q p.op).val < i.val + 1 ↔ Repeated.slot q p.op ≤ i :=
    Nat.lt_succ_iff
  simp only [FlexBits.toIndex, FlexBits.value, matrix, cmp]
  split <;> rfl

theorem last_at (queries : Game.QueryBound A (q+1)) (x : Draw P m q h) :
    FlexBits.worlds n q h (Prod.mk x ⁻¹' lastEvent hh e fill k A pad i true) =
    FlexBits.worlds n q h (Prod.mk x ⁻¹' lastEvent hh e fill k A pad i false) := by
  let I := expose fill (book hh i x) (clip q h (stage hh fill x (i.val+1)))
  let B := monitor A i (book hh i x)
  have limit : Game.QueryBound B (q+1) := Screen.queries _ queries
  have eq := FlexBits.position_measure hh pad
    (fun tr ↦ Screen.judge k i.val tr = true) i (FlexBits.value hh (raw e x))
    (I.tree_once B k (fun _ ↦ pad)) (I.tree_all k limit)
  have actual (a : Grid n q h) :
      (I.tree B k).fill (read hh pad (matrix e x a (i.val+1))) =
      (I.tree B k).fill (FlexBits.toIndex hh i (FlexBits.value hh (raw e x)) a) := by
    rw [← toIndex_eq]
    exact (I.tree_positive k limit).fill_eq fun p ok ↦ by rw [read, ite_eq_left ok]; rfl
  simp only [← actual] at eq
  unfold lastEvent execute
  simpa only [Set.preimage_ofPred_eq, FlexEnd.At.cut, ↓reduceIte, Bool.false_eq_true, I, B] using eq

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem project_last (n m q h : Nat) :
    MeasurePreserving (fun w : Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2))
      (reserve S n m q h) ((draws S m q h).prod (FlexBits.worlds n q h)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  have drop : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  exact (measurePreserving_prodAssoc μ (grid n q h) t).comp
    ((Sources.exchange μ t (grid n q h)).comp (drop.prod (MeasurePreserving.id (grid n q h))))

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem prob_last (b : Bool) :
    prob hh e fill k A pad i S (q+1) b = ((draws S m q h).prod
      (FlexBits.worlds n q h)).real (lastEvent hh e fill k A pad i b) := by
  let E := lastEvent hh e fill k A pad i b
  have pre : {w | full hh e fill k A pad i (q+1) b w = true} =
      (fun w : Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := by
    ext w
    rw [Set.mem_ofPred_eq, full, min_eq_right (by have := i.isLt; omega)]
    rfl
  rw [prob, pre]
  exact (project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem last
    (queries : Game.QueryBound A (q+1)) :
    diff (prob hh e fill k A pad i S (q+1)) = 0 := by
  rw [diff, prob_last, prob_last, sub_eq_zero, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (lastEvent hh e fill k A pad i true)).measurableSet,
    Measure.prod_apply (Set.to_countable (lastEvent hh e fill k A pad i false)).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ (last_at hh e fill k A pad i queries))
end Proofs.BeeKEM.Security.Live.Wide.Plain
