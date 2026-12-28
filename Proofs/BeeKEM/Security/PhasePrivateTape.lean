module

public import Proofs.BeeKEM.Security.PhaseCostPruneTests
public import Proofs.BeeKEM.Security.LotteryCostRetryMean
public import Proofs.BeeKEM.Security.PhaseLearningJointClose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

abbrev count (r : Nat → Nat) (z : Nat) := 2 ^ r z

theorem positive (r : Nat → Nat) (z : Nat) : 0 < count r z := Nat.two_pow_pos _

theorem short {r : Nat → Nat} (pr : PolyBound r) : Lottery.Short (count r) :=
  Lottery.short_pow pr

abbrev DrawCode (r : Nat → Nat) (X : Nat → Type) := ∀ z, Fin (count r z) → Tick (X z)

abbrev Original (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) (r : Nat → Nat) :=
  DrawCode r (fun z ↦ Actor.Code (P z) (m z) (bits z) (σ z))

abbrev Tagged (P : Nat → Suite) (bits m q : Nat → Nat) (σ : Nat → Type) (r : Nat → Nat) :=
  DrawCode r (fun z ↦ Actor.Tagged (P z) (m z) (bits z) (q z) (σ z))

variable {X : Nat → Type} {r : Nat → Nat}

def fix (A : DrawCode r X) (i z : Nat) : X z :=
  (A z ⟨i % count r z,Nat.mod_lt i (positive r z)⟩).value

theorem fix_eq (A : DrawCode r X) (z : Nat) (i : Fin (count r z)) :
    fix A i.val z = (A z i).value := by
  simp only [fix,Nat.mod_eq_of_lt i.isLt]

def read (A : DrawCode r X) (z : Nat) (u : Bits (r z)) : Tick (X z) :=
  let ticket := encode u
  let v := A z ticket.value
  ⟨v.value,ticket.steps+v.steps⟩

theorem read_value (A : DrawCode r X) (z : Nat) (u : Bits (r z)) :
    (read A z u).value = fix A ((rank (r z)) u).val z := by
  simp only [read,encode_value]
  exact (fix_eq A z _).symm

def Fast (A : DrawCode r X) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z i, (A z i).steps ≤ p z

theorem Fast.read_steps {A : DrawCode r X} (fast : Fast A) (pr : PolyBound r) :
    ∃ p, PolyBound p ∧ ∀ z u, (read A z u).steps ≤ p z := by
  obtain ⟨p,hp,le⟩ := fast
  refine ⟨_,(((PolyBound.const 8).mul pr).add (PolyBound.const 2)).add hp,fun z u ↦ ?_⟩
  simp only [read,encode_steps]
  exact Nat.add_le_add_left (le z _) _

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def event (A : DrawCode r X) (z : Nat) (E : X z → Set Ω) : Set (Bits (r z) × Ω) :=
  {w | w.2 ∈ E (read A z w.1).value}

theorem average (A : DrawCode r X) (z : Nat) (E : X z → Set Ω)
    (meas : ∀ a, MeasurableSet (E a)) :
    ((uniform (r z)).prod μ).real (event A z E) =
      mean fun i : Fin (count r z) ↦ μ.real (E (fix A i.val z)) := by
  have mp : MeasurePreserving (rank (r z)).symm (finite (Fin (count r z))) (uniform (r z)) :=
    finite_preserving _
  have ok : MeasurableSet (event A z E) := FreshTape.sections fun u ↦ meas (read A z u).value
  have equiv := mp.prod (MeasurePreserving.id μ)
  rw [← equiv.measureReal_preimage ok.nullMeasurableSet,
    Lottery.Retry.Compile.average_prob _ (ok.preimage equiv.measurable)]
  apply congrArg mean
  funext i
  apply congrArg (Measure.real μ)
  ext ω
  change ω ∈ E (read A z ((rank (r z)).symm i)).value ↔ _
  rw [read_value,Equiv.apply_symm_apply]

theorem signed (A : DrawCode r X) (z : Nat) (E : Bool → X z → Set Ω)
    (meas : ∀ b a, MeasurableSet (E b a)) :
    diff (fun b ↦ ((uniform (r z)).prod μ).real (event A z (E b))) =
      mean fun i : Fin (count r z) ↦ diff (fun b ↦ μ.real (E b (fix A i.val z))) := by
  simp_rw [average μ A z _ (meas _)]
  exact diff_mean _

end Proofs.BeeKEM.Security.Live.Phase.Private
