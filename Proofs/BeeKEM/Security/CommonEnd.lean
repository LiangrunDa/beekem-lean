module

public import Proofs.BeeKEM.Security.CommonReads
public import Proofs.BeeKEM.Security.SelectEnd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable (F : Component m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def lastEvent (b : Bool) : Set (Draw P m q h × FlexBits.World n q h) :=
  let M := F.mask
  {w | execute F hh fill k pad (table w.1) (book M w.1) (stage M hh fill w.1 (q+1))
    (A (Derived.tags w.1)) (matrix g M w.1 w.2.1 (q+1)) w.2.2 b = true}

variable {use : User m → Nat → Prop} (inc : Includes F use)
    (reads : ∀ t, Public.Reads use (A t))

include inc reads in
theorem last_at (limit : ∀ t, Game.QueryBound (A t) (q+1)) (x : Draw P m q h) :
    FlexBits.worlds n q h (Prod.mk x ⁻¹' lastEvent F hh g fill k A pad true) =
    FlexBits.worlds n q h (Prod.mk x ⁻¹' lastEvent F hh g fill k A pad false) := by
  let M := F.mask
  let I := expose fill (book M x) (Plain.clip q h (stage M hh fill x (q+1)))
  let B := monitor M (table x) (book M x) (A (Derived.tags x))
  have bound : Game.QueryBound B (q+1) := queries _ _ _ (limit _)
  let out : Plain.Grid n q h → Public.Root (User m) P → Bits n := fun a ↦ Plain.read hh pad (matrix g M x a (q+1))
  let Z : Nat → ℝ≥0∞ := fun u ↦ FlexBits.worlds n q h
    {w | F.test (((I.tree B k).fill (out w.1)).eval
      (ReadTree.cut u (Position.extend w.2 pad))) = true}
  have next (i : Slot q) : Z i.val = Z (i.val+1) := by
    cases active : F.mask.row i with
    | false =>
      apply congrArg (FlexBits.worlds n q h)
      ext w
      simp only [Set.mem_ofPred_eq]
      rw [inactive inc I (monitor_reads M _ _ (reads (Derived.tags x))) k _ _ i active]
    | true =>
      have eq := FlexMask.position_measure hh pad F.Accept i M.row (FlexBits.value hh (raw g x))
        active (I.tree_once B k (fun _ ↦ pad)) (I.tree_all k bound)
      have actual (a : Plain.Grid n q h) :
          (I.tree B k).fill (out a) =
          (I.tree B k).fill (FlexMask.toIndex hh i M.row (FlexBits.value hh (raw g x)) a) := by
        rw [← Select.last_matrix]
        exact (I.tree_positive k bound).fill_eq fun p ok ↦ by
          rw [show out a = Plain.read hh pad (matrix g M x a (q+1)) from rfl,
            Plain.read, ite_eq_left ok]
          rfl
      simp only [← actual] at eq
      exact eq
  have all (u : Nat) (hu : u ≤ q+1) : Z 0 = Z u := by
    induction u with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (next ⟨j, hu⟩)
  exact all _ le_rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem prob_last (b : Bool) :
    prob F hh g fill k A pad S (q+1) b = ((draws S m q h).prod
      (FlexBits.worlds n q h)).real (lastEvent F hh g fill k A pad b) := by
  let E := lastEvent F hh g fill k A pad b
  have pre : {w | full F hh g fill k A pad (q+1) b w = true} =
      (fun w : Plain.Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := by
    rfl
  rw [prob, pre]
  exact (Plain.project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

include inc reads in
theorem last
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    diff (prob F hh g fill k A pad S (q+1)) = 0 := by
  rw [diff, prob_last, prob_last, sub_eq_zero, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (lastEvent F hh g fill k A pad true)).measurableSet,
    Measure.prod_apply (Set.to_countable (lastEvent F hh g fill k A pad false)).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ (last_at F hh g fill k A pad inc reads queries))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
