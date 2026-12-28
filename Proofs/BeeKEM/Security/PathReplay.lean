module

public import Proofs.BeeKEM.Security.PathProjection
public import Proofs.BeeKEM.Security.PositionInput

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open MeasureTheory IdealSecret

structure Replay (P : Suite) (W V : Type) (n h : Nat) where
  encode : P.SK ↪ Bits n
  fill : P.SK
  recover : W → P.PK → P.PK → (Fin h → Version P) → Option (Bits n → V)
  check : V → Bool

namespace Replay

variable {P : Suite} {W V : Type} {h n : Nat} (R : Replay P W V n h)
    {width : Fin h → Nat}

def delivery : Delivery P W n h where
  encode := R.encode
  fill := R.fill
  observe w pk top vs z :=
    match R.recover w pk top vs with
    | none => false
    | some next => R.check (next z)

def selected (x : Input P W width) : Position.Choice (Bits n) V :=
  (R.recover x.1.2 x.1.1.1 x.1.1.2.1 (versions x.1.1.2 x.2)).map
    (fun next ↦ (R.encode x.1.1.2.2, next))

def event (width : Fin h → Nat) (b : Bool) : Set (Input P W width × Bits n) :=
  {x | Position.observe (fun v ↦ R.check v = true) b x.2 (R.selected x.1)}

theorem real_iff (b : Bool) (x : Sample P W n width) :
    R.delivery.run 0 b x = true ↔ project x ∈ R.event width b := by
  simp only [Delivery.run, frames_zero, Delivery.inspect, delivery, event, Set.mem_ofPred_eq,
    selected, project, Root.candidate]
  cases R.recover x.1.2 x.1.1.1.1 x.1.1.1.2.1 (versions x.1.1.1.2 (fun i ↦ strip (x.2 i))) <;>
    simp [Position.observe]

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]

theorem real_prob (S : Sources P W) (width : Fin h → Nat) (b : Bool) :
    R.delivery.prob width S 0 b =
      ((S.inputs width).prod (uniform n)).real (R.event width b) := by
  let E := R.event width b
  have eq : {x : Sample P W n width | R.delivery.run 0 b x = true} = project ⁻¹' E :=
    Set.ext (R.real_iff b)
  exact (congrArg (S.samples n width).real eq).trans
    ((S.project_preserving n width).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet)

end Replay
end Proofs.BeeKEM.Security.Batch.Path
