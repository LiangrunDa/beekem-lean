module

public import Proofs.BeeKEM.Security.OracleRandomBitsGame
public import Proofs.BeeKEM.Security.WideCorrectLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace RoundTrip

open Batch.Path (Sources)
open Live.Wide
open Live.Phase.Learning.Meter (Primitive)

variable {P : Suite} {n m q h : Nat}

abbrev Local (P : Suite) := Batch.Pair P × P.Coins
abbrev TrialInput (P : Suite) := (Batch.Pair P × Batch.Pair P) × P.DK

def test (e : P.SK ↪ Bits n) (a : Local P) : Atomic.Key P := fun y ↦
  let c := P.enc y.tested a.1.2 a.2
  let r := P.dec y.tested c
  ⟨decide (r.map e ≠ some (e a.1.2)), 3*n+8⟩

theorem test_value (e : P.SK ↪ Bits n) (a : Local P) (y : OneKey.Meter.Input P) :
    (test e a y).value = true ↔ (y.tested,a.2) ∈ badInputs P a.1.2 := by
  simp only [test,decide_eq_true_eq,badInputs,Set.mem_ofPred_eq]
  cases P.dec y.tested (P.enc y.tested a.1.2 a.2) <;> simp

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def joint : Measure (Local P × TrialInput P) :=
  (S.pairs.prod S.coins).prod ((S.pairs.prod S.pairs).prod S.keys)

def fail (e : P.SK ↪ Bits n) (b : Bool) (w : Local P × TrialInput P) : Bool :=
  (test e w.1 (OneKey.Meter.challenge b w.2)).value

noncomputable def independentError : ℝ≥0∞ :=
  S.pairs.prod (S.keys.prod S.coins) {a | a.2 ∈ badInputs P a.1.2}

noncomputable def actualError : ℝ≥0∞ :=
  S.pairs.prod ((S.pairs.prod (S.pairs.map Prod.fst)).prod S.coins)
    {a | (P.share a.2.1.2 a.2.1.1.2, a.2.2) ∈ badInputs P a.1.2}

theorem shuffle {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : TrialInput P → X)
    (p : MeasurePreserving f ((S.pairs.prod S.pairs).prod S.keys) μ) :
    MeasurePreserving (fun x : Local P × TrialInput P ↦ (x.1.1, f x.2, x.1.2))
      (joint S) (S.pairs.prod (μ.prod S.coins)) :=
  ((MeasurePreserving.id S.pairs).prod Measure.measurePreserving_swap).comp
    ((measurePreserving_prodAssoc _ _ μ).comp ((MeasurePreserving.id _).prod p))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem ideal (e : P.SK ↪ Bits n) :
    joint S {x | fail e false x = true} = independentError S := by
  have a := shuffle S S.keys Prod.snd measurePreserving_snd
  unfold independentError
  rw [← a.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg (joint S)
  ext w
  exact test_value e w.1 (OneKey.Meter.challenge false w.2)

omit [Countable P.DK] [MeasurableSingletonClass P.DK] in
theorem real (e : P.SK ↪ Bits n) :
    joint S {x | fail e true x = true} = actualError S := by
  have fst : MeasurePreserving (Prod.fst : Batch.Pair P → P.PK) S.pairs (S.pairs.map Prod.fst) :=
    ⟨measurable_fst,rfl⟩
  have a := shuffle S _ _ (((MeasurePreserving.id S.pairs).prod fst).comp measurePreserving_fst)
  unfold actualError
  rw [← a.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg (joint S)
  ext w
  exact test_value e w.1 (OneKey.Meter.challenge true w.2)

theorem of_fixed {ε : ℝ≥0∞} (ok : FixedMessageCorrect P (S.keys.prod S.coins) ε) :
    independentError S ≤ ε := by
  unfold independentError
  apply (Measure.prod_apply_le (Set.to_countable _).measurableSet).trans
  calc
    _ ≤ ∫⁻ _a, ε ∂S.pairs := lintegral_mono fun a ↦ ok a.2
    _ = ε := by simp

end RoundTrip

end Proofs.BeeKEM.Security.Oracle.RandomBits
