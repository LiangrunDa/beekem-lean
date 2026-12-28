module

public import Proofs.BeeKEM.Security.VaryRate
public import Proofs.BeeKEM.Security.LiveFlexEndLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem project_last (n m q h : Nat) :
    MeasurePreserving (fun w : Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2))
      (reserve S n m q h) ((draws S m q h).prod (FlexEnd.worlds S.keys n q h)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  have drop : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  exact (measurePreserving_prodAssoc μ (grid S q h) t).comp
    ((Sources.exchange μ t (grid S q h)).comp (drop.prod (MeasurePreserving.id (grid S q h))))

def lastEvent (b : Bool) : Set (Draw P m q h × FlexEnd.World P n q h) :=
  {w | evaluate hh k A enc pad (stage hh fill w.1 (q+1)) (Derived.tags w.1) w.2.1 w.2.2 b = true}

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem prob_last (b : Bool) :
    prob hh fill k A enc pad S (q+1) b = ((draws S m q h).prod
      (FlexEnd.worlds S.keys n q h)).real (lastEvent hh fill k A enc pad b) := by
  let E := lastEvent hh fill k A enc pad b
  have pre : {w | full hh fill k A enc pad (q+1) b w = true} =
      (fun w : Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := by
    ext w
    have done : matrix w.1.1.1 w.2 (q+1) = w.2 := by
      funext i
      rw [matrix, ite_eq_left i.isLt]
    simp only [full, done, E, lastEvent, Set.mem_ofPred_eq, Set.mem_preimage]
  rw [prob, pre]
  exact (project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

omit [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins] in
theorem last_at (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (x : Draw P m q h) :
    FlexEnd.worlds S.keys n q h (Prod.mk x ⁻¹' lastEvent hh fill k A enc pad true) =
    FlexEnd.worlds S.keys n q h (Prod.mk x ⁻¹' lastEvent hh fill k A enc pad false) := by
  let I := clip (stage hh fill x (q+1))
  let B := A (Derived.tags x)
  have eq := FlexEnd.same_test S.keys hh pad enc uniformKey (fun tr ↦ verdict k tr = true)
    (I.tree_once B k (fun _ ↦ pad)) (I.tree_all k (queries (Derived.tags x)))
  unfold lastEvent evaluate
  simpa only [Set.preimage_ofPred_eq, I, B] using eq

theorem last (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    diff (prob hh fill k A enc pad S (q+1)) = 0 := by
  rw [diff, prob_last, prob_last, sub_eq_zero, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (lastEvent hh fill k A enc pad true)).measurableSet,
    Measure.prod_apply (Set.to_countable (lastEvent hh fill k A enc pad false)).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ (last_at hh fill k A enc pad S uniformKey queries))

end Proofs.BeeKEM.Security.Live.Wide.Varying
