module

public import Proofs.BeeKEM.Security.CommonRouteWeight
public import Proofs.BeeKEM.Security.CommonMassRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (k : Nat)
    (p : Draw P m q h → Transcript (User m) → Prop)

def test (b : Bool) : Set (Coins (Draw P m q h) (Bits n)) :=
  {ω | p ω.1 (Public.visible ((D.derived f).game.run
    (A (Derived.tags ω.1)) k (fun _ ↦ b) ω))}

def phase (b : Bool) : Set (Coins (Draw P m q h) (Bits n)) :=
  let T := D.derivedView f (fun x ↦ A (Derived.tags x)) k
  {ω | p ω.1 ((T ω.1).eval (ReadTree.cut (cut q b) ω.2))}

theorem memory (b : Bool) : Past (cut q b) (phase D f A k p b) := by
  intro x y eq
  simp only [phase, Set.mem_ofPred_eq, eq.1, ReadTree.cut_prefix eq.2]

theorem real : test D f A k p true = phase D f A k p true := by
  ext ω
  exact Set.ext_iff.mp (Mass.first D f (fun x ↦ A (Derived.tags x)) k (p ω.1)) ω

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem measurable (b : Bool) : MeasurableSet (test D f A k p b) := by
  apply FreshTape.sections
  intro x
  exact (Mass.measurable D f (fun y ↦ A (Derived.tags y)) k (p x) b).preimage
    (measurable_const.prodMk measurable_id)

variable (S : Sources P Unit)

theorem endpoint (limit : ∀ t, Game.QueryBound (A t) (q+1)) (b : Bool) :
    (law (draws S m q h) (uniform n)).real (test D f A k p b) =
      (law (draws S m q h) (uniform n)).real (phase D f A k p b) := by
  cases b with
  | true => rw [real]
  | false =>
    apply congrArg ENNReal.toReal
    rw [law, Measure.prod_apply (measurable D f A k p false),
      Measure.prod_apply (memory D f A k p false).measurableSet]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    refine Eq.trans (Mass.ideal D f (fun y ↦ A (Derived.tags y)) k (p x) x) (congrArg _ ?_)
    ext t
    simp only [phase, Set.mem_ofPred_eq, Set.mem_preimage, Data.derivedView,
      cut, Bool.false_eq_true, ↓reduceIte, ((D.publicInputs x).tree_bounded k (limit _) _).last]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census
