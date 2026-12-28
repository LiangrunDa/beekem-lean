module

public import Proofs.BeeKEM.Security.OracleOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.OneKey

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (ρ : Measure W) (kg : Measure (Batch.Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable def samples (r : Nat) : Measure (Sample P W r) :=
  (Batch.law ρ kg dk enc r).prod ((kg.prod kg).prod dk)

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg]
    [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]

instance samples_probability (r : Nat) : IsProbabilityMeasure (samples ρ kg dk enc r) := by
  unfold samples
  infer_instance

theorem refresh_preserving (i : Fin r) :
    MeasurePreserving (refresh i) (samples ρ kg dk enc r) (Batch.law ρ kg dk enc r) := by
  let peers := Measure.pi fun _ : Fin r ↦ kg
  let keys := Measure.pi fun _ : Fin r ↦ dk
  let coins := Measure.pi fun _ : Fin r ↦ enc
  have drop : MeasurePreserving Prod.snd (kg.prod kg) kg := measurePreserving_snd
  have pairs := (drop.prod (FiniteRefresh.preserving (fun _ : Fin r ↦ kg) i)).comp
    (Batch.Pool.regroup kg peers kg kg)
  have shift := ((measurePreserving_prodAssoc keys dk coins).symm _).comp
    (((MeasurePreserving.id keys).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc keys coins dk))
  have later := ((FiniteRefresh.preserving (fun _ : Fin r ↦ dk) i).prod
    (MeasurePreserving.id coins)).comp shift
  have both := (pairs.prod later).comp
    (Batch.Pool.regroup (kg.prod peers) (keys.prod coins) (kg.prod kg) dk)
  exact ((MeasurePreserving.id ρ).prod both).comp (measurePreserving_prodAssoc ρ
    ((kg.prod peers).prod (keys.prod coins)) ((kg.prod kg).prod dk))

theorem valid (r : Nat) {K : Keys P} (pair : ∀ᵐ a ∂kg, K.sk a.1 = a.2) :
    ∀ᵐ t ∂Batch.law ρ kg dk enc r, Valid K t := by
  let peers := Measure.pi fun _ : Fin r ↦ kg
  let L := Batch.law ρ kg dk enc r
  have many : MeasurePreserving (fun t : Batch.Tape P W r ↦ t.2.1) L (kg.prod peers) :=
    measurePreserving_fst.comp measurePreserving_snd
  have first : MeasurePreserving Prod.fst (kg.prod peers) kg := measurePreserving_fst
  have rest : MeasurePreserving Prod.snd (kg.prod peers) peers := measurePreserving_snd
  refine ((first.comp many).quasiMeasurePreserving.ae pair).and (ae_all_iff.mpr fun i ↦ ?_)
  have read := (measurePreserving_eval (fun _ : Fin r ↦ kg) i).comp (rest.comp many)
  exact read.quasiMeasurePreserving.ae pair

theorem simulate_ae (C : Batch.HKR P W) {q : Nat} (i : Fin C.count) (live : i.val < q)
    (b : Bool) {K : Keys P} (pair : ∀ᵐ a ∂kg, K.sk a.1 = a.2) :
    ∀ᵐ x ∂samples ρ kg dk enc C.count,
      (compile C q).play i.val b x = stage C (if b then i.val else i.val+1) (refresh i x) :=
  ((refresh_preserving ρ kg dk enc i).quasiMeasurePreserving.ae
    (valid ρ kg dk enc _ pair)).mono fun x h ↦ simulate C i live b x h

end Proofs.BeeKEM.Security.Oracle.OneKey
