module

public import Proofs.BeeKEM.Security.SelectEngine
public import Proofs.BeeKEM.Security.LiveFlexMask
public import Proofs.BeeKEM.Security.PlainEnd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (F : Plan m q L) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q) (r : Fin L)

def lastEvent (b : Bool) : Set (Draw P m q h × FlexBits.World n q h) :=
  let M := F.mask i r
  {w | execute F hh fill k pad i r (table w.1) (book M w.1) (stage M hh fill w.1 (q+1))
    (A (Derived.tags w.1)) (matrix g M w.1 w.2.1 (q+1)) w.2.2 b = true}

theorem last_matrix (M : Mask m q) (x : Draw P m q h) (a : Plain.Grid n q h) :
    FlexBits.value (U := User m) (P := P) hh (matrix g M x a (q+1)) =
    FlexMask.toIndex hh i M.row (FlexBits.value hh (raw g x)) a := by
  funext p
  simp only [FlexMask.toIndex, FlexBits.value, matrix, (Repeated.slot q p.op).isLt, true_and]
  split <;> rfl

theorem last_at (limit : ∀ t, Game.QueryBound (A t) (q+1)) (x : Draw P m q h) :
    FlexBits.worlds n q h (Prod.mk x ⁻¹' lastEvent F hh g fill k A pad i r true) =
    FlexBits.worlds n q h (Prod.mk x ⁻¹' lastEvent F hh g fill k A pad i r false) := by
  let M := F.mask i r
  let I := expose fill (book M x) (Plain.clip q h (stage M hh fill x (q+1)))
  let B := monitor M (table x) (book M x) (A (Derived.tags x))
  have bound : Game.QueryBound B (q+1) := queries _ _ _ (limit _)
  have eq := FlexMask.position_measure hh pad
    (fun tr ↦ judge F.part k i r tr = true) i M.row (FlexBits.value hh (raw g x)) (F.active i r)
    (I.tree_once B k (fun _ ↦ pad)) (I.tree_all k bound)
  have actual (a : Plain.Grid n q h) :
      (I.tree B k).fill (Plain.read hh pad (matrix g M x a (q+1))) =
      (I.tree B k).fill (FlexMask.toIndex hh i M.row (FlexBits.value hh (raw g x)) a) := by
    rw [← last_matrix]
    exact (I.tree_positive k bound).fill_eq fun p ok ↦ by rw [Plain.read, ite_eq_left ok]; rfl
  simp only [← actual] at eq
  unfold lastEvent execute tree
  simpa only [Set.preimage_ofPred_eq, FlexEnd.At.cut, ↓reduceIte, Bool.false_eq_true, I, B, M] using eq

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem prob_last (b : Bool) :
    prob F hh g fill k A pad i r S (q+1) b = ((draws S m q h).prod
      (FlexBits.worlds n q h)).real (lastEvent F hh g fill k A pad i r b) := by
  let E := lastEvent F hh g fill k A pad i r b
  have pre : {w | full F hh g fill k A pad i r (q+1) b w = true} =
      (fun w : Plain.Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := by
    rfl
  rw [prob, pre]
  exact (Plain.project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem last
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    diff (prob F hh g fill k A pad i r S (q+1)) = 0 := by
  rw [diff, prob_last, prob_last, sub_eq_zero, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (lastEvent F hh g fill k A pad i r true)).measurableSet,
    Measure.prod_apply (Set.to_countable (lastEvent F hh g fill k A pad i r false)).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ (last_at F hh g fill k A pad i r queries))

end Proofs.BeeKEM.Security.Live.Wide.Select
