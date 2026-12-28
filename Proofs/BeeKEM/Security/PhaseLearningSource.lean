module

public import Proofs.BeeKEM.Security.PhaseLearningSample
public import Proofs.BeeKEM.Security.LotteryCostDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.AddressSampler (finite finite_preserving finite_prod)

variable {Ω α : Type} {w n Q : Nat}

theorem finite_block (n Q : Nat) : finite (Fin Q → Bits n) = block (uniform n) Q := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  simp only [block,Measure.pi_singleton,uniform_singleton,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,one_div,ENNReal.inv_pow,← pow_mul]
  simp [finite, Bits,← pow_mul,ENNReal.inv_pow]

theorem finite_ticket (w n Q : Nat) :
    MeasurePreserving (ticket n w Q) (finite (Seed n w Q))
      ((finite (Fin w)).prod (block (uniform n) Q)) := by
  rw [← finite_block, finite_prod]
  exact finite_preserving _

theorem rate_eq (p : Fin w → Bool) :
    (finite (Fin w)).real {i | p i = true} = rate p := by
  simp only [measureReal_def,finite,Measure.uniformOfFinset_apply,Set.mem_ofPred_eq,
    Finset.card_univ,Fintype.card_fin,ENNReal.toReal_div,ENNReal.toReal_natCast,rate,hits]

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} {X : Fin w → Ω}

def SameLaw (μ : Measure Ω) (run : Coins Ω (Bits n) → α)
    (train : Seed n w Q → α) : Prop :=
  ∀ E : Set α, (law μ (uniform n)).real (run ⁻¹' E) =
    (finite (Seed n w Q)).real (train ⁻¹' E)

theorem same_law (source : MeasurePreserving X (finite (Fin w)) μ)
    (run : Coins Ω (Bits n) → α)
    (locality : ∀ x y, Before Q x y → run x = run y) :
    SameLaw μ run (run ∘ (sample (Q := Q) X)) := by
  intro E
  let read := fun a : Ω × (Fin Q → Bits n) ↦ run (a.1,cat a.2 (fun _ _ ↦ false))
  let clip := fun y : Nat → Bits n ↦ fun i : Fin Q ↦ y i.val
  let event := read ⁻¹' E
  have proj : run ⁻¹' E = Prod.map id clip ⁻¹' event := by
    ext ω
    apply iff_of_eq
    exact congrArg (· ∈ E) (locality ω _ ⟨rfl, fun j hj ↦
      (cat_before (clip ω.2) (fun _ _ ↦ false) ⟨j,hj⟩).symm⟩)
  have meas : NullMeasurableSet event (μ.prod (block (uniform n) Q)) := (Set.to_countable event).measurableSet.nullMeasurableSet
  have outer := (MeasurePreserving.id μ).prod (head_preserving (uniform n) Q)
  have draw := (source.prod (MeasurePreserving.id (block (uniform n) Q))).comp
    (finite_ticket w n Q)
  rw [proj]
  exact (outer.measureReal_preimage meas).trans (draw.measureReal_preimage meas).symm

end Proofs.BeeKEM.Security.Live.Phase.Learning
