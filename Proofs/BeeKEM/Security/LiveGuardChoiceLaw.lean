module

public import Proofs.BeeKEM.Security.LiveGuardChoiceFinite
public import Proofs.BeeKEM.Security.FixedSampling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n q h : Nat} {W V : Type} {width : Fin h → Nat}
    (K : Keys P) (e : P.SK ↪ Bits n) (A : Game.Player Bool (Pair.Response P n))
    (k : Nat) (u : Bool) (i : Slot q) (r : Earlier i)
    (R : Replay P (Side W n (i.val+1)) V n h) (f : Input P W width → Draw P q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [MeasurableSpace W]
    [Countable P.PK] [Countable P.SK] [Countable P.Coins] [Countable W]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins] [MeasurableSingletonClass W]
    {S : Sources P W} {μ : Measure (Draw P q)}

theorem part_prob (mp : MeasurePreserving f (S.inputs width) μ) (b : Bool)
    (same : ∀ᵐ x ∂S.inputs width, ∀ t z,
      ((f x, t), z) ∈ partSingle K e A k u i r b ↔ (attach x t, z) ∈ R.event width b) :
    (law μ (uniform n)).real (partEvent K e A k u i r b) =
      R.delivery.prob width (S.withPrefix n (i.val+1)) 0 b := by
  have : IsProbabilityMeasure μ := by rw [← mp.map_eq]; infer_instance
  have : Countable (Draw P q) := by infer_instance
  let t := Position.block (uniform n) (i.val+1)
  let left := (mp.prod (MeasurePreserving.id t)).prod (MeasurePreserving.id (uniform n))
  let right := (S.attach_preserving width n (i.val+1)).prod (MeasurePreserving.id (uniform n))
  rw [part_single_eq, Replay.real_prob]
  refine ReplayCoupling.measureReal_eq_ae left right
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet ?_
  have pr : MeasurePreserving Prod.fst (((S.inputs width).prod t).prod (uniform n))
      ((S.inputs width).prod t) := measurePreserving_fst
  have fst : MeasurePreserving Prod.fst ((S.inputs width).prod t) (S.inputs width) :=
    measurePreserving_fst
  exact ((fst.comp pr).quasiMeasurePreserving.ae same).mono fun x eq ↦ eq x.1.2 x.2

theorem part_prob_both (mp : MeasurePreserving f (S.inputs width) μ)
    (same : ∀ᵐ x ∂S.inputs width, ∀ t z b,
      ((f x, t), z) ∈ partSingle K e A k u i r b ↔ (attach x t, z) ∈ R.event width b) (b : Bool) :
    (law μ (uniform n)).real (partEvent K e A k u i r b) =
      R.delivery.prob width (S.withPrefix n (i.val+1)) 0 b :=
  part_prob K e A k u i r R f mp b (same.mono fun _ h t z ↦ h t z b)

end Proofs.BeeKEM.Security.Live.Repeated
