module

public import Proofs.BeeKEM.Security.FixedSampling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {U Ω W : Type} [DecidableEq U] {P : Suite} {n h i q : Nat} {width : Fin h → Nat}
    (D : Data U Ω P n) (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)
    (fill : P.SK) (M : Simulator U P (Side W n (i+1)) n (i+1) h) (f : Ω → Input P W width)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable Ω] [MeasurableSingletonClass Ω] {S : Sources P W}

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]

theorem fixed_prob (mp : MeasurePreserving f μ (S.inputs width))
    (same : ∀ᵐ x ∂μ, ∀ t, D.Fits A k fill M (i, x, t) (attach (f x) t)) (b : Bool) :
    (Position.finiteLaw μ (uniform n) (i+1)).real
      (Position.single (D.controller.tree A k) (Game.Accept k true) (i+1) i b) =
    (D.replay A k fill M).delivery.prob width (S.withPrefix n (i+1)) 0 b := by
  let L := Position.finiteLaw μ (uniform n) (i+1)
  let E := Position.single (D.controller.tree A k) (Game.Accept k true) (i+1) i b
  let F := (D.replay A k fill M).event width b
  rw [Replay.real_prob]
  refine ReplayCoupling.measureReal_eq_ae (MeasurePreserving.id L) (S.lift_preserving n (i+1) mp)
    (Set.to_countable E).measurableSet (Set.to_countable F).measurableSet ?_
  have pr : MeasurePreserving Prod.fst L (μ.prod (Position.block (uniform n) (i+1))) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (μ.prod (Position.block (uniform n) (i+1))) μ :=
    measurePreserving_fst
  refine ((fst.comp pr).quasiMeasurePreserving.ae same).mono fun x eq ↦ ?_
  have hit := D.select_eq A k fill M (eq x.1.2)
  have yes := Position.trial_iff (D.controller.tree A k)
    (keep := Public.visible) (F := fun t ↦ verdict k t = true) (P := Game.Accept k true)
    (verdict_iff k) (D.encode fill) b (q := i+1) (i, x.1.1, x.1.2) x.2
  simp only [Function.comp_apply] at hit
  rw [hit] at yes
  exact Iff.trans ⟨fun e ↦ ⟨Nat.lt_succ_self i, e⟩, fun e ↦ e.2⟩ yes

theorem event_prob (mp : MeasurePreserving f μ (S.inputs width))
    (same : ∀ᵐ x ∂μ, ∀ t, D.Fits A k fill M (i, x, t) (attach (f x) t)) (b : Bool) :
    (law μ (uniform n)).real
      (Position.event (D.controller.tree A k) (Game.Accept k true) i b) =
    (D.replay A k fill M).delivery.prob width (S.withPrefix n (i+1)) 0 b := by
  rw [Position.single_eq _ _ _ _ (Nat.le_succ i) b]
  exact D.fixed_prob A k fill M f mp same b

variable [Countable P.DK] [MeasurableSingletonClass P.DK]

theorem fixed_bound (queries : Game.QueryBound A q)
    (one : ∀ᵐ x ∂μ, ∃ u t, (D.publicInputs x).Single k A u (i+1) t)
    (mp : MeasurePreserving f μ (S.inputs width))
    (same : ∀ᵐ x ∂μ, ∀ t, D.Fits A k fill M (i, x, t) (attach (f x) t)) :
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      (D.replay A k fill M).delivery.expense width (S.withPrefix n (i+1)) := by
  rw [D.ki_fixed queries one]
  rw [D.fixed_prob A k fill M f mp same true, D.fixed_prob A k fill M f mp same false]
  exact Delivery.bound _ _ _

end Proofs.BeeKEM.Security.Live.Data
