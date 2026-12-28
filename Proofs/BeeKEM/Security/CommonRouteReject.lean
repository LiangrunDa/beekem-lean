module

public import Proofs.BeeKEM.Security.CommonRouteStart
public import Proofs.BeeKEM.Security.ResidualSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (R : Branch P m q h X) (J : X → Design m q k L M)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

def reject (b : Bool) : Set (Coins (Draw P m q h) (Bits n)) :=
  {ω | ω ∈ Residual.event (J (R ω.1)).ok D f (fun x ↦ A (Derived.tags x)) k b}

def outside (b : Bool) : Set (Coins (Draw P m q h) (Bits n)) :=
  {ω | ω ∈ Position.stage (D.derivedView f (fun x ↦ A (Derived.tags x)) k)
    (Residual.outside (J (R ω.1)).ok k) (cut q b)}

theorem outside_past (b : Bool) : Past (cut q b) (outside R J D f A b) := by
  intro x y eq
  simp only [outside, Position.stage, Set.mem_ofPred_eq, eq.1, ReadTree.cut_prefix eq.2]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def missed (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real (reject R J D f A b)

def Full : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true t → (J (R x)).ok t = true

theorem zero (ok : Full R J D f A S) (b : Bool) : missed R J D f A S b = 0 := by
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  rw [missed, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  refine (fst.quasiMeasurePreserving.ae ok).mono fun ω hx hbad ↦ ?_
  obtain ⟨t,same⟩ := Residual.realized D f B k ω.1 ω.2 (fun _ ↦ b)
  change Residual.outside (J (R ω.1)).ok k
    (Public.visible ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) (ω.1,ω.2))) at hbad
  rw [same] at hbad
  exact Bool.false_ne_true (hbad.2.symm.trans (hx t hbad.1))

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem measurable (b : Bool) : MeasurableSet (reject R J D f A b) := by
  apply FreshTape.sections
  intro x
  exact (Residual.measurable (J (R x)).ok D f (fun x ↦ A (Derived.tags x)) k b).preimage
    (measurable_const.prodMk measurable_id)

theorem endpoint (limit : ∀ t, Game.QueryBound (A t) (q+1)) (b : Bool) :
    missed R J D f A S b =
      (law (draws S m q h) (uniform n)).real (outside R J D f A b) := by
  unfold missed
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  cases b
  · rw [measureReal_def, measureReal_def, law, Measure.prod_apply (measurable R J D f A false),
      Measure.prod_apply (outside_past R J D f A false).measurableSet]
    apply congrArg ENNReal.toReal
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    refine Eq.trans (Residual.ideal (J (R x)).ok D f B k x) (congrArg _ ?_)
    ext t
    simp only [outside, cut, Bool.false_eq_true, ↓reduceIte, Position.stage, Set.mem_ofPred_eq,
      Set.mem_preimage, Data.derivedView, B, ((D.publicInputs x).tree_bounded k (limit _) _).last]
  · apply congrArg
    ext w
    exact Set.ext_iff.mp (Residual.first (J (R w.1)).ok D f B k) w

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
