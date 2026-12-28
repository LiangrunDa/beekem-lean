module

public import Proofs.BeeKEM.Security.PoolBranch

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open MeasureTheory

variable {P : Suite} {W : Type} {N : Nat}
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (ρ : Measure W) (kg : Measure (Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable def registrations (N : Nat) : Measure (Register P W N) :=
  ρ.prod (kg.prod (Measure.pi fun _ : Fin N ↦ kg))

noncomputable def extras (N : Nat) : Measure (Extra P N) :=
  (Measure.pi fun _ : Fin N ↦ dk).prod (Measure.pi fun _ : Fin N ↦ enc)

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg] [IsProbabilityMeasure dk]
    [IsProbabilityMeasure enc]

instance (N : Nat) : IsProbabilityMeasure (registrations (P := P) ρ kg N) := by
  unfold registrations
  infer_instance

instance (N : Nat) : IsProbabilityMeasure (extras (P := P) dk enc N) := by
  unfold extras
  infer_instance

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] in
theorem extra_preserving (s : Selection N) :
    MeasurePreserving (s.extra (P := P)) (extras (P := P) dk enc N)
      (extras (P := P) dk enc s.width) :=
  (read_preserving s.index dk).prod (read_preserving s.index enc)

theorem local_preserving (s : Selection N) :
    MeasurePreserving
      (fun t : Tape P W N ↦ localTape s (separate t).1 (s.extra (separate t).2))
      (law (P := P) ρ kg dk enc N) (law (P := P) ρ kg dk enc s.width) :=
  (MeasurePreserving.id ρ).prod
    (((MeasurePreserving.id kg).prod (read_preserving s.index kg)).prod
      (extra_preserving dk enc s))

omit [IsProbabilityMeasure ρ] in
theorem separate_preserving (N : Nat) :
    MeasurePreserving separate (law (P := P) ρ kg dk enc N)
      ((registrations (P := P) ρ kg N).prod (extras (P := P) dk enc N)) :=
  (measurePreserving_prodAssoc ρ (kg.prod (Measure.pi fun _ : Fin N ↦ kg))
    (extras (P := P) dk enc N)).symm _

noncomputable def branch (select : Register P W N → Selection N)
    (run : ∀ x, Extra P (select x).width → Bool) : ℝ :=
  (∫⁻ x, (extras (P := P) dk enc (select x).width) {u | run x u = true}
    ∂(registrations (P := P) ρ kg N)).toReal

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

omit [IsProbabilityMeasure ρ] in
theorem branch_eq (select : Register P W N → Selection N)
    (run : ∀ x, Extra P (select x).width → Bool)
    (full : Tape P W N → Bool)
    (eq : ∀ t, full t = run (separate t).1 ((select (separate t).1).extra (separate t).2)) :
    (law (P := P) ρ kg dk enc N).real {t | full t = true} = branch ρ kg dk enc select run := by
  let E := {y : Register P W N × Extra P N | run y.1 ((select y.1).extra y.2) = true}
  have pre : {t | full t = true} = separate ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) (eq t))
  have hE := (Set.to_countable E).measurableSet
  rw [pre, (separate_preserving ρ kg dk enc N).measureReal_preimage hE.nullMeasurableSet,
    measureReal_def, Measure.prod_apply hE, branch]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro x
  exact (extra_preserving dk enc (select x)).measure_preimage
    (Set.to_countable {u | run x u = true}).measurableSet.nullMeasurableSet

omit [IsProbabilityMeasure ρ] in
theorem KeyTest.law (B : KeyTest P W N) (b : Bool) :
    hkr (law (P := P) ρ kg dk enc) B.compile b = branch ρ kg dk enc B.chosen (B.run b) :=
  branch_eq ρ kg dk enc B.chosen (B.run b) (B.compile.run b) (B.exact_run b)

omit [IsProbabilityMeasure ρ] in
theorem MessageTest.law (C : MessageTest P W N) (b : Bool) :
    cpa (law (P := P) ρ kg dk enc) C.compile b = branch ρ kg dk enc C.chosen (C.run b) :=
  branch_eq ρ kg dk enc C.chosen (C.run b) (C.compile.run b) (C.exact_run b)

end Proofs.BeeKEM.Security.Batch.Pool
