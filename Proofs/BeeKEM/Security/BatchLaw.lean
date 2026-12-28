module

public import Proofs.BeeKEM.Security.AveragingLaw
public import Proofs.BeeKEM.Security.Batch
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch

open MeasureTheory Averaging

variable {P : Suite} {W : Type}

abbrev Bundle (P : Suite) (W : Type) := ∀ r, Tape P W r

def HKR.lift (B : HKR P W) (b : Bool) (t : Bundle P W) : Bool :=
  B.run b (t B.count)

def CPA.lift (C : CPA P W) (b : Bool) (t : Bundle P W) : Bool :=
  C.run b (t C.count)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem HKR.lift_measurable {B : HKR P W} {b : Bool} (meas : Measurable (B.run b)) :
    Measurable (B.lift b) :=
  meas.comp (measurable_pi_apply B.count)

theorem CPA.lift_measurable {C : CPA P W} {b : Bool} (meas : Measurable (C.run b)) :
    Measurable (C.lift b) :=
  meas.comp (measurable_pi_apply C.count)

section General

variable (ν : ∀ r, Measure (Tape P W r)) [∀ r, IsProbabilityMeasure (ν r)]

theorem bundle_law {r : Nat} {f : Tape P W r → Bool} (meas : Measurable f) :
    (Measure.infinitePi ν).real {t | f (t r) = true} = (ν r).real {w | f w = true} := by
  have event : MeasurableSet {w | f w = true} := meas (measurableSet_singleton true)
  exact (measurePreserving_eval_infinitePi ν r).measureReal_preimage event.nullMeasurableSet

theorem hkr_lift (meas : ∀ (B : HKR P W) b, Measurable (B.run b)) :
    primitiveProb (Measure.infinitePi ν) HKR.lift = hkr ν := by
  funext B b
  exact bundle_law ν (meas B b)

theorem cpa_lift (meas : ∀ (C : CPA P W) b, Measurable (C.run b)) :
    primitiveProb (Measure.infinitePi ν) CPA.lift = cpa ν := by
  funext C b
  exact bundle_law ν (meas C b)

theorem hkr_run_law (meas : ∀ (B : HKR P W) b, Measurable (B.run b))
    (c L : Nat) (h : Nat → Nat) (u : Averaging.Plan (HKR P W)) (b : Bool) :
    ((draw c L).prod (Measure.infinitePi ν)).real {r | run c L h u HKR.lift b r = true} =
      uniform (hkr ν) c L h u b := by
  rw [← hkr_lift ν meas]
  exact run_law (fun B bit ↦ HKR.lift_measurable (meas B bit)) c L h u b

theorem cpa_run_law (meas : ∀ (C : CPA P W) b, Measurable (C.run b))
    (c L : Nat) (h : Nat → Nat) (u : Averaging.Plan (CPA P W)) (b : Bool) :
    ((draw c L).prod (Measure.infinitePi ν)).real {r | run c L h u CPA.lift b r = true} =
      uniform (cpa ν) c L h u b := by
  rw [← cpa_lift ν meas]
  exact run_law (fun C bit ↦ CPA.lift_measurable (meas C bit)) c L h u b

end General

section Discrete

variable [Countable W] [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
  [MeasurableSingletonClass W] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
  [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem HKR.run_measurable (B : HKR P W) (b : Bool) : Measurable (B.run b) :=
  measurable_of_countable _

theorem CPA.run_measurable (C : CPA P W) (b : Bool) : Measurable (C.run b) :=
  measurable_of_countable _

variable (ν : ∀ r, Measure (Tape P W r)) [∀ r, IsProbabilityMeasure (ν r)]

theorem hkr_run_law_discrete (c L : Nat) (h : Nat → Nat) (u : Averaging.Plan (HKR P W))
    (b : Bool) :
    ((draw c L).prod (Measure.infinitePi ν)).real {r | run c L h u HKR.lift b r = true} =
      uniform (hkr ν) c L h u b :=
  hkr_run_law ν HKR.run_measurable c L h u b

theorem cpa_run_law_discrete (c L : Nat) (h : Nat → Nat) (u : Averaging.Plan (CPA P W))
    (b : Bool) :
    ((draw c L).prod (Measure.infinitePi ν)).real {r | run c L h u CPA.lift b r = true} =
      uniform (cpa ν) c L h u b :=
  cpa_run_law ν CPA.run_measurable c L h u b

variable {U Ω S R : Type} [MeasurableSpace Ω]
  {G : Game U Ω S R} {A : Game.Player U R} {μ : Measure Ω} {κ c n : Nat}
  {h : Nat → Nat} {u : Averaging.Plan (HKR P W)} {v : Averaging.Plan (CPA P W)}
  (ρ : Measure W) (kg : Measure (Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg] [IsProbabilityMeasure dk]
  [IsProbabilityMeasure enc]

theorem averaged_ki_law (budget : G.Budget A c n) (hk : 1 ≤ κ)
    (sim : G.AveragedPaths μ A κ c n (hkr (law (P := P) ρ kg dk enc))
      (cpa (law (P := P) ρ kg dk enc)) h u v) :
    let L := Nat.clog 2 (n+2)
    let toss := (draw c L).prod (Measure.infinitePi (law (P := P) ρ kg dk enc))
    G.ki μ A κ ≤ 2 * (c : ℝ) * L *
      (Hybrid.gap (primitiveProb toss (fun a ↦ run c L h a HKR.lift)) u +
        Hybrid.gap (primitiveProb toss (fun a ↦ run c L h a CPA.lift)) v) := by
  let ν := law (P := P) ρ kg dk enc
  rw [← hkr_lift ν HKR.run_measurable, ← cpa_lift ν CPA.run_measurable] at sim
  exact Game.averaged_ki_programs budget hk
    (fun B bit ↦ HKR.lift_measurable (B.run_measurable bit))
    (fun C bit ↦ CPA.lift_measurable (C.run_measurable bit)) sim

end Discrete

end Proofs.BeeKEM.Security.Batch
