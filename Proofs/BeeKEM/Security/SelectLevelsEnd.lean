module

public import Proofs.BeeKEM.Security.SelectLevelsRate
public import Proofs.BeeKEM.Security.LiveFlexMask
public import Proofs.BeeKEM.Security.PlainEnd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q) (s : Nat)

def endEvent (b : Bool) : Set (Draw P m q h × FlexBits.World n q h) :=
  {w | execute M test hh fill k pad i b (table w.1) (book M.leaves w.1) (stage M hh fill w.1 s)
    (A (Derived.tags w.1)) (matrix g M w.1 w.2.1 s) w.2.2 = true}

theorem end_matrix (x : Draw P m q h) (past : i.val < s) (deep : h ≤ M.keep i)
    (w : FlexBits.World n q h) (r : FlexBits.Row n h) :
    FlexBits.value (U := User m) (P := P) hh (matrix g M x (FlexBits.replace i w r).1 s) =
    FlexMask.toIndex hh i (fun j ↦ decide (j = i))
      (FlexBits.value hh (matrix g M x w.1 s)) (FlexBits.replace i w r).1 := by
  funext p
  by_cases hit : Repeated.slot q p.op = i
  · have lt := (FlexEnd.level hh p).isLt.trans_le deep
    simp [FlexMask.toIndex, FlexBits.value, matrix, hit, past, lt]
  · simp [FlexMask.toIndex, FlexBits.value, matrix, FlexBits.replace, hit]

theorem end_at (past : i.val < s) (deep : h ≤ M.keep i)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (x : Draw P m q h) :
    FlexBits.worlds n q h (Prod.mk x ⁻¹' endEvent M test hh g fill k A pad i s true) =
    FlexBits.worlds n q h (Prod.mk x ⁻¹' endEvent M test hh g fill k A pad i s false) := by
  let I := expose fill (book M.leaves x) (Plain.clip q h (stage M hh fill x s))
  let B := monitor M (table x) (book M.leaves x) (A (Derived.tags x))
  have bound : Game.QueryBound B (q+1) := queries _ _ _ (limit _)
  have move := FlexBits.replace_preserving n h i
  rw [← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    ← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet]
  refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
  let mask := fun j ↦ decide (j = i)
  let other := FlexBits.value (U := User m) (P := P) hh (matrix g M x w.1 s)
  have eq := FlexMask.conditional hh pad (fun tr ↦ test tr = true) i mask other w
    (by simp [mask]) (I.tree_once B k (fun _ ↦ pad)) (I.tree_all k bound)
  have actual (r : FlexBits.Row n h) :
      (I.tree B k).fill (Plain.read hh pad (matrix g M x (FlexBits.replace i w r).1 s)) =
      (I.tree B k).fill (FlexMask.toIndex hh i mask other (FlexBits.replace i w r).1) := by
    rw [← end_matrix M hh g i s x past deep w r]
    exact (I.tree_positive k bound).fill_eq fun p ok ↦ by rw [Plain.read, ite_eq_left ok]; rfl
  simp only [← actual] at eq
  exact eq

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem prob_end (b : Bool) :
    prob M test hh g fill k A pad i b S s = ((draws S m q h).prod
      (FlexBits.worlds n q h)).real (endEvent M test hh g fill k A pad i s b) := by
  let E := endEvent M test hh g fill k A pad i s b
  have pre : {w | full M test hh g fill k A pad i b s w = true} =
      (fun w : Plain.Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := rfl
  rw [prob, pre]
  exact (Plain.project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem last (past : i.val < s) (deep : h ≤ M.keep i)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) :
    prob M test hh g fill k A pad i true S s = prob M test hh g fill k A pad i false S s := by
  rw [prob_end, prob_end, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (endEvent M test hh g fill k A pad i s true)).measurableSet,
    Measure.prod_apply (Set.to_countable (endEvent M test hh g fill k A pad i s false)).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ (end_at M test hh g fill k A pad i s past deep limit))

theorem flex_pair (enc : P.DK → Bits n) {K : Keys P} (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (deep : h ≤ M.keep i) (limit : ∀ t, Game.QueryBound (A t) (q+1)) :
    diff (fun b ↦ prob M test hh (derived enc) fill k A pad i b S 0) =
      ∑ a : Fin (i.val+1), diff (fun b ↦
        flexDelta M test hh fill k A pad i (Fin.castLE i.isLt a) b enc S) := by
  have tel := fun b ↦ flex_telescope M test hh fill k A pad i b enc v independent uniformKey
    (i.val+1) i.isLt
  simp only [diff, Finset.sum_sub_distrib, ← tel]
  rw [last M test hh (derived enc) fill k A pad i (i.val+1) S (by omega) deep limit]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
