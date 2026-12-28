module

public import Proofs.BeeKEM.Security.JointSampler

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession.Joint

open MeasureTheory IdealSecret Batch.Root
open scoped ENNReal

section Trial

variable {P : Suite} {n : Nat} {Ω : Type}

abbrev WrapInput (P : Suite) :=
  (Batch.Pair P × (Fin 1 → P.PK)) × (Fin 1 → P.Coins)

def actual (x : WrapInput P) : P.DK × P.Coins :=
  (P.share (x.1.2 0) x.1.1.2, x.2 0)

def badDraw (P : Suite) : Set (Draw P) :=
  {x | actual x.2 ∈ badInputs P x.1.2.2}

theorem trial_event (D : Data Ω P n) :
    {x | ¬ (D.trial x).ok} = D.rootInput ⁻¹' badDraw P := rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (kg : Measure (Batch.Pair P)) (enc : Measure P.Coins)

noncomputable def wrapLaw : Measure (WrapInput P) :=
  (kg.prod (Measure.pi fun _ : Fin 1 ↦ kg.map Prod.fst)).prod (Measure.pi fun _ : Fin 1 ↦ enc)

noncomputable def actualLaw : Measure (P.DK × P.Coins) := (wrapLaw kg enc).map actual

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {kg enc} {ρ : Measure (Origin P)} [IsProbabilityMeasure ρ] {ε : ℝ≥0∞}

theorem badDraw_le (fixed : FixedMessageCorrect P (actualLaw kg enc) ε) :
    inputs ρ kg enc 1 (badDraw P) ≤ ε := by
  change ρ.prod (wrapLaw kg enc) (badDraw P) ≤ ε
  apply (Measure.prod_apply_le (Set.to_countable (badDraw P)).measurableSet).trans
  calc
    _ ≤ ∫⁻ _x, ε ∂ρ := by
      apply lintegral_mono
      intro x
      have h := fixed x.2.2
      rw [actualLaw, Measure.map_apply (measurable_of_countable _)
        (Set.to_countable _).measurableSet] at h
      exact h
    _ = ε := by simp

theorem trial_le [MeasurableSpace Ω] (D : Data Ω P n) {μ : Measure Ω}
    (sample : MeasurePreserving D.rootInput μ (inputs ρ kg enc 1))
    (fixed : FixedMessageCorrect P (actualLaw kg enc) ε) :
    μ {x | ¬ (D.trial x).ok} ≤ ε := by
  rw [trial_event, sample.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact badDraw_le fixed

end Trial

section Family

variable {P : Nat → Suite} {bits : Nat → Nat} (K : ∀ z, Keys (P z))
    (encode : ∀ z, (P z).SK ↪ Bits (bits z))

abbrev sessions (z : Nat) := generate (K z) (encode z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (p : Batch.Sources P (fun z ↦ Origin (P z)))

noncomputable abbrev draws (z : Nat) := inputs (p.seed z) (p.pairs z) (p.encryption z) 1

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem sessions_sampled (root : ∀ z, ∀ᵐ x ∂p.seed z, (K z).sk x.2.1 = x.2.2)
    (leaf : ∀ z, ∀ᵐ x ∂p.pairs z, (K z).sk x.1 = x.2) :
    Sampled (sessions K encode) (draws p) p :=
  fun z ↦ sampled (K z) (encode z) (p.encryption z) (root z) (leaf z)

variable [∀ z, Countable (P z).DK] [∀ z, MeasurableSingletonClass (P z).DK]
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}

theorem generated_main (root : ∀ z, ∀ᵐ x ∂p.seed z, (K z).sk x.2.1 = x.2.2)
    (leaf : ∀ z, ∀ᵐ x ∂p.pairs z, (K z).sk x.1 = x.2)
    (fixed : ∀ z, FixedMessageCorrect (P z) (actualLaw (p.pairs z) (p.encryption z)) (ε z))
    (small : Negligible ε)
    {efficient : Players P bits → Prop}
    (tests : ∀ A, efficient A → ∃ q, (∀ z, Game.QueryBound (A z) (q z)) ∧
      (∀ b, UniformSmall (hkGap (sessions K encode) p fill A q b)) ∧
      (∀ b, UniformSmall (seGap (sessions K encode) p fill A q b)) ∧
      UniformSmall (outputGap (sessions K encode) p fill A q)) :
    (protocol (sessions K encode) (draws p)).experiment.Secure efficient ∧
      ∀ A, ((protocol (sessions K encode) (draws p)).runs A).Correct
        (protocol (sessions K encode) (draws p)).experiment.law := by
  have sample := sessions_sampled K encode p root leaf
  apply main sample _ tests
  exact small.mono (fun z ↦ trial_le (sessions K encode z) (sample z) (fixed z))

end Family

end Proofs.BeeKEM.Security.OneSession.Joint
