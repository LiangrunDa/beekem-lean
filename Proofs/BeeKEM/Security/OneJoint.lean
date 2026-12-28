module

public import Proofs.BeeKEM.Security.RootOutput
public import Proofs.BeeKEM.Security.OneObservation

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession.Data

open MeasureTheory IdealSecret SingleChallenge Batch.Root

variable {P : Suite} {Ω : Type} {n : Nat} (D : Data Ω P n)

def rootInput (x : Ω) : Input P 1 :=
  let L := D.layer x
  ((D.initial x, L.parent, L.message), ((L.focus, L.source), L.publicView.peer), L.coins)

theorem rootInput_version (x : Ω) : broadcast (D.rootInput x) = D.version x := rfl

theorem rootInput_secret (x : Ω) : D.encode (D.rootInput x).1.2.2 = D.secret x := rfl

variable (filler : P.SK) (A : Player P n) (c k : Nat)

def rootProgram : Delivery P n where
  count := 1
  encode := D.encode
  filler := filler
  observe := observe A c k

theorem delivery_event (b : Bool) :
    Prod.map D.rootInput id ⁻¹' (D.rootProgram filler A c k).event b = D.event A c k b := rfl

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]
    {μ : Measure Ω} {ρ : Measure (Origin P)} {kg : Measure (Batch.Pair P)}
    (dk : Measure P.DK) {enc : Measure P.Coins}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg]
    [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem delivery_probability (sample : MeasurePreserving D.rootInput μ (inputs ρ kg enc 1))
    (b : Bool) :
    (μ.prod (uniform n)).real (D.event A c k b) =
      Batch.outcome (tapes ρ kg dk enc n) ((D.rootProgram filler A c k).context b) true true := by
  rw [← (D.rootProgram filler A c k).probability ρ kg dk enc b, ← D.delivery_event filler A c k b]
  apply (sample.prod (MeasurePreserving.id (uniform n))).measureReal_preimage
  exact (Set.to_countable _).measurableSet.nullMeasurableSet

variable [Countable P.DK] [MeasurableSingletonClass P.DK]

theorem joint_bound {l : Nat} (budget : D.controller.source.game.Budget A c l) (hk : 1 ≤ k)
    (sample : MeasurePreserving D.rootInput μ (inputs ρ kg enc 1)) :
    let ν := tapes ρ kg dk enc n
    let B := D.rootProgram filler A c k
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      B.cost ν true + Hybrid.gap (outputGame ρ kg dk enc D.encode) B.test + B.cost ν false := by
  dsimp only
  rw [← gap_eq_output]
  rw [D.ki_eq A c k μ budget hk, D.delivery_probability filler A c k dk sample true,
    D.delivery_probability filler A c k dk sample false]
  exact (D.rootProgram filler A c k).bound _

theorem joint_bound_of_pairing {l : Nat} (budget : D.controller.source.game.Budget A c l)
    (hk : 1 ≤ k) (sample : MeasurePreserving D.rootInput μ (inputs ρ kg enc 1))
    {Ξ : Type} [MeasurableSpace Ξ] {γ : Measure Ξ} [IsProbabilityMeasure γ]
    {f g : Ξ → Output P n}
    (h₁ : MeasurePreserving f γ (outputLaw ρ D.encode true))
    (h₀ : MeasurePreserving g γ (outputLaw ρ D.encode false)) :
    let ν := tapes ρ kg dk enc n
    let B := D.rootProgram filler A c k
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      B.cost ν true + γ.real {x | f x ≠ g x} + B.cost ν false :=
  (D.joint_bound filler A c k dk budget hk sample).trans (add_le_add
    (add_le_add le_rfl (output_gap_le ρ kg dk enc D.encode _ h₁ h₀)) le_rfl)

end Proofs.BeeKEM.Security.OneSession.Data
