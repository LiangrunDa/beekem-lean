module

public import Proofs.BeeKEM.Security.LiveAuthorLaw
public import Proofs.BeeKEM.Security.FixedSampling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {U Ω W : Type} [DecidableEq U] {P : Suite} {n h i q : Nat} {width : Fin h → Nat}
    (D : Data U Ω P n) (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)
    (u : U) (pad : Bits n)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [Countable Ω] [MeasurableSingletonClass Ω] {S : Sources P W}
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.Coins]

theorem author_single_prob (R : Replay P (Side W n q) (Transcript U) n h)
    (f : Input P W width → Ω) (lt : i < q) (mp : MeasurePreserving f (S.inputs width) μ)
    (same : ∀ᵐ x ∂S.inputs width, ∀ t, D.authorSelect A k u pad (i, f x, t) =
      R.selected (attach x t))
    (check : ∀ t, R.check (Public.visible t) = true ↔ Game.Accept k true t) (b : Bool) :
    (Position.finiteLaw μ (uniform n) q).real (D.authorSingle A k q i u b) =
      R.delivery.prob width (S.withPrefix n q) 0 b := by
  let t := Position.block (uniform n) q
  let left := (mp.prod (MeasurePreserving.id t)).prod (MeasurePreserving.id (uniform n))
  let right := (S.attach_preserving width n q).prod (MeasurePreserving.id (uniform n))
  rw [Replay.real_prob]
  refine ReplayCoupling.measureReal_eq_ae left right
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet ?_
  have pr : MeasurePreserving Prod.fst (((S.inputs width).prod t).prod (uniform n))
      ((S.inputs width).prod t) := measurePreserving_fst
  have fst : MeasurePreserving Prod.fst ((S.inputs width).prod t) (S.inputs width) :=
    measurePreserving_fst
  refine ((fst.comp pr).quasiMeasurePreserving.ae same).mono fun x eq ↦ ?_
  have matchRun := D.authorSingle_iff A k u pad (q := q) (i, f x.1.1, x.1.2)
    lt x.2 b (F := fun t ↦ R.check t = true) check
  simp only [Function.comp_apply] at eq
  rw [eq x.1.2] at matchRun
  exact matchRun

theorem author_prob (R : Replay P (Side W n (i+1)) (Transcript U) n h)
    (f : Input P W width → Ω) (mp : MeasurePreserving f (S.inputs width) μ)
    (same : ∀ᵐ x ∂S.inputs width, ∀ t, D.authorSelect A k u pad (i, f x, t) =
      R.selected (attach x t))
    (check : ∀ t, R.check (Public.visible t) = true ↔ Game.Accept k true t) (b : Bool) :
    (law μ (uniform n)).real (D.authorEvent A k i u b) =
      R.delivery.prob width (S.withPrefix n (i+1)) 0 b := by
  have : IsProbabilityMeasure μ := by rw [← mp.map_eq]; infer_instance
  rw [D.author_single_eq A k μ (uniform n) (Nat.le_succ i)]
  exact D.author_single_prob A k u pad R f (Nat.lt_succ_self i) mp same check b

variable [Countable P.DK] [MeasurableSingletonClass P.DK]

theorem author_bound (R : Replay P (Side W n (i+1)) (Transcript U) n h)
    (f : Input P W width → Ω) (mp : MeasurePreserving f (S.inputs width) μ)
    (same : ∀ᵐ x ∂S.inputs width, ∀ t, D.authorSelect A k u pad (i, f x, t) =
      R.selected (attach x t))
    (check : ∀ t, R.check (Public.visible t) = true ↔ Game.Accept k true t) :
    |(law μ (uniform n)).real (D.authorEvent A k i u true) -
      (law μ (uniform n)).real (D.authorEvent A k i u false)| ≤
      R.delivery.expense width (S.withPrefix n (i+1)) := by
  rw [D.author_prob A k u pad R f mp same check true,
    D.author_prob A k u pad R f mp same check false]
  exact Delivery.bound _ _ _

end Proofs.BeeKEM.Security.Live.Data
