module

public import Proofs.BeeKEM.Security.PathReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open MeasureTheory IdealSecret

variable {P : Suite} {Ω W T V : Type} {h n q : Nat} {width : Fin h → Nat}

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [MeasurableSpace Ω]

structure Coupling (μ : Measure Ω) (S : Sources P W) (n q : Nat) (width : Fin h → Nat) where
  Space : Type
  [meas : MeasurableSpace Space]
  joint : Measure Space
  [prob : IsProbabilityMeasure joint]
  left : Space → Position.Input Ω (Bits n) q
  right : Space → Input P W width
  left_mp : MeasurePreserving left joint (Position.inputs μ (uniform n) q)
  right_mp : MeasurePreserving right joint (S.inputs width)

attribute [instance] Coupling.meas Coupling.prob

namespace Coupling

variable {μ : Measure Ω} {S : Sources P W} (C : Coupling μ S n q width)
    (D : Ω → ReadTree (Bits n) T) (keep : T → V) (R : Replay P W V n h)

def bad : Set C.Space :=
  {x | Position.select D keep (R.encode R.fill) (C.left x) ≠ R.selected (C.right x)}

noncomputable def error : ℝ := C.joint.real (C.bad D keep R)

theorem exact_error
    (eq : ∀ᵐ x ∂C.joint, Position.select D keep (R.encode R.fill) (C.left x) =
      R.selected (C.right x)) : C.error D keep R = 0 := by
  have null : C.joint (C.bad D keep R) = 0 := eq
  rw [error, measureReal_def, null, ENNReal.toReal_zero]

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]
variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]

theorem transfer {F : T → Prop} (ok : ∀ t, R.check (keep t) = true ↔ F t) (b : Bool) :
    |Position.prob μ (uniform n) D F q b - R.delivery.prob width S 0 b| ≤
      C.error D keep R := by
  let extra := MeasurePreserving.id (uniform n)
  let E := Position.trial D F q b
  let G := R.event width b
  let B := C.bad D keep R ×ˢ (Set.univ : Set (Bits n))
  have mass : (C.joint.prod (uniform n)).real B = C.error D keep R := by
    simp [B, error, measureReal_def]
  rw [← mass, R.real_prob]
  apply ReplayCoupling.measureReal_gap_le
    ((Position.attach μ (uniform n) q).comp (C.left_mp.prod extra)) (C.right_mp.prod extra)
    (Set.to_countable E).measurableSet (Set.to_countable G).measurableSet
  refine ae_of_all _ fun x out ↦ ?_
  have eq : Position.select D keep (R.encode R.fill) (C.left x.1) =
      R.selected (C.right x.1) := by
    by_contra ne
    exact out ⟨ne, trivial⟩
  exact (Position.trial_iff D ok (R.encode R.fill) b (C.left x.1) x.2).trans
    (iff_of_eq (congrArg (Position.observe (fun v ↦ R.check v = true) b x.2) eq))

variable [Countable P.DK] [MeasurableSingletonClass P.DK]

theorem bound {F : T → Prop} (ok : ∀ t, R.check (keep t) = true ↔ F t) :
    |diff (Position.prob μ (uniform n) D F q)| ≤
      R.delivery.expense width S + 2 * C.error D keep R := by
  let r := Position.prob μ (uniform n) D F q
  let s := R.delivery.prob width S 0
  have eq : diff r = (s true - s false) + ((r true - s true) - (r false - s false)) := by
    unfold diff
    ring
  change |diff r| ≤ _
  rw [eq, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (R.delivery.bound width S)
    ((abs_sub _ _).trans (add_le_add (C.transfer D keep R ok true) (C.transfer D keep R ok false))))

end Coupling
end Proofs.BeeKEM.Security.Batch.Path
