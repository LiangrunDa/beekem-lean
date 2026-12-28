module

public import Proofs.BeeKEM.Security.PathAverage
public import Proofs.BeeKEM.Security.OracleOneKeyFamily
public import Proofs.BeeKEM.Security.OracleSingleFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

open Averaging (Sampler)
open Batch.Path (diff)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (ρ : Measure W) (kg : Measure (Batch.Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable def OneKey.rateOf (C : Sampler (Batch.HKR P W)) (r : Nat) : Bool → ℝ :=
  (C.translate (fun a ↦ OneKey.compile a r)).prob (OneKey.prob ρ kg dk enc)

noncomputable def Single.rateOf (C : Sampler (Batch.CPA P W)) (r : Nat) : Bool → ℝ :=
  (C.translate (fun a ↦ Single.compile a r)).prob (Single.prob ρ kg dk enc)

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg]
    [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]
    [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem OneKey.factor (C : Sampler (Batch.HKR P W))
    {K : Keys P} (pair : ∀ᵐ a ∂kg, K.sk a.1 = a.2)
    (fit : C.Allows (fun a ↦ a.count ≤ r)) :
    diff (C.prob (Batch.hkr (Batch.law ρ kg dk enc))) =
      (r : ℝ) * diff (OneKey.rateOf ρ kg dk enc C r) :=
  C.signed_factor (fun a ↦ OneKey.compile a r) fit
    (fun a h ↦ OneKey.signed ρ kg dk enc a pair h)

omit [Countable P.SK] [MeasurableSingletonClass P.SK] in
theorem cipher_rate (C : Batch.CPA P W) (b : Bool) :
    (cipherLaw ρ kg dk enc C.count).real {t | (compileCipher C).play b t = true} =
      Batch.cpa (Batch.law ρ kg dk enc) C b := by
  let E := {t | (compileCipher C).play b t = true}
  have eq : toCipher ⁻¹' E = {t | C.run b t = true} := by
    ext t
    exact iff_of_eq (congrArg (· = true) (((compileCipher C).project b t).trans (cipher_run C b t)))
  have law := toCipher_preserving (P := P) ρ kg dk enc (compileCipher C).width
  have out := law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet
  rw [eq] at out
  exact out.symm

omit [Countable P.SK] [MeasurableSingletonClass P.SK] in
theorem Single.factor (C : Sampler (Batch.CPA P W))
    (fit : C.Allows (fun a ↦ a.count ≤ r)) :
    diff (C.prob (Batch.cpa (Batch.law ρ kg dk enc))) =
      (r : ℝ) * diff (Single.rateOf ρ kg dk enc C r) := by
  apply C.signed_factor (fun a ↦ Single.compile a r) fit
  intro a h
  rw [← cipher_rate, ← cipher_rate]
  exact Single.signed ρ kg dk enc a h

end Proofs.BeeKEM.Security.Oracle
