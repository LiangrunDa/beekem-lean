module

public import Proofs.BeeKEM.Security.RootSampling
public import Proofs.BeeKEM.Security.ReplayCoupling

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Root

open MeasureTheory IdealSecret

abbrev Output (P : Suite) (n : Nat) := P.PK × P.PK × Bits n

abbrev Extras (P : Suite) (r : Nat) :=
  (P.PK × (Fin r → P.PK)) × (Fin r → P.DK) × (Fin r → P.Coins)

variable {P : Suite} {n r : Nat}

def display (encode : P.SK ↪ Bits n) (b : Bool) (s : Seed P n) : Output P n :=
  (s.1.1, s.1.2.1, candidate encode b s)

def expose (encode : P.SK ↪ Bits n) (b : Bool) (t : Tape P (Seed P n) r) :
    Output P n × Extras P r :=
  (display encode b t.1, ((view t).focus, (view t).peer), t.2.2)

def Test.event (T : Test P n) : Set (Output P n × Extras P T.count) :=
  {x | T.run x.1.1 x.1.2.1 x.1.2.2 ⟨x.2.1.1, x.2.1.2⟩ x.2.2.1 x.2.2.2 = true}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins]
    (ρ : Measure (Origin P)) (kg : Measure (Pair P)) (dk : Measure P.DK)
    (enc : Measure P.Coins) (encode : P.SK ↪ Bits n)

noncomputable def outputLaw (b : Bool) : Measure (Output P n) :=
  (ρ.prod (uniform n)).map (display encode b)

noncomputable def extras (r : Nat) : Measure (Extras P r) :=
  ((kg.map Prod.fst).prod (Measure.pi fun _ : Fin r ↦ kg.map Prod.fst)).prod
    ((Measure.pi fun _ : Fin r ↦ dk).prod (Measure.pi fun _ : Fin r ↦ enc))

noncomputable def outputGame (T : Test P n) (b : Bool) : ℝ :=
  ((outputLaw ρ encode b).prod (extras kg dk enc T.count)).real T.event

variable [IsProbabilityMeasure kg]
    [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]
    [Countable P.PK] [Countable P.SK] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]

theorem expose_preserving (r : Nat) (b : Bool) :
    MeasurePreserving (expose encode b) (tapes ρ kg dk enc n r)
      ((outputLaw ρ encode b).prod (extras kg dk enc r)) := by
  have origin : MeasurePreserving (display encode b) (ρ.prod (uniform n)) (outputLaw ρ encode b) :=
    ⟨measurable_of_countable _, rfl⟩
  have pk : MeasurePreserving Prod.fst kg (kg.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have peers := measurePreserving_pi (fun _ : Fin r ↦ kg) (fun _ ↦ kg.map Prod.fst)
    (f := fun _ ↦ Prod.fst) (fun _ ↦ pk)
  exact origin.prod ((pk.prod peers).prod (MeasurePreserving.id _))

variable [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem game_eq_output (T : Test P n) (b : Bool) :
    game (tapes ρ kg dk enc n) encode T b = outputGame ρ kg dk enc encode T b :=
  (expose_preserving ρ kg dk enc encode T.count b).measureReal_preimage
    (Set.to_countable T.event).measurableSet.nullMeasurableSet

theorem gap_eq_output (T : Test P n) :
    Hybrid.gap (game (tapes ρ kg dk enc n) encode) T =
      Hybrid.gap (outputGame ρ kg dk enc encode) T := by
  rw [Hybrid.gap, game_eq_output, game_eq_output]
  rfl

omit [Countable P.SK] [MeasurableSingletonClass P.SK] in

theorem output_gap_le (T : Test P n) {Ξ : Type} [MeasurableSpace Ξ]
    {γ : Measure Ξ} [IsProbabilityMeasure γ] {f g : Ξ → Output P n}
    (h₁ : MeasurePreserving f γ (outputLaw ρ encode true))
    (h₀ : MeasurePreserving g γ (outputLaw ρ encode false)) :
    Hybrid.gap (outputGame ρ kg dk enc encode) T ≤ γ.real {x | f x ≠ g x} := by
  let χ := extras kg dk enc T.count
  have : IsProbabilityMeasure χ := by unfold χ extras; infer_instance
  let E := {x | f x ≠ g x} ×ˢ (Set.univ : Set (Extras P T.count))
  have mass : (γ.prod χ).real E = γ.real {x | f x ≠ g x} := by
    simp [E, measureReal_def]
  rw [← mass]
  apply ReplayCoupling.measureReal_gap_le (h₁.prod (MeasurePreserving.id χ))
    (h₀.prod (MeasurePreserving.id χ)) (Set.to_countable T.event).measurableSet
    (Set.to_countable T.event).measurableSet
  refine ae_of_all _ fun x outside ↦ ?_
  have eq : f x.1 = g x.1 := by
    by_contra ne
    exact outside ⟨ne, trivial⟩
  change (f x.1, x.2) ∈ T.event ↔ (g x.1, x.2) ∈ T.event
  rw [eq]

end Proofs.BeeKEM.Security.Batch.Root
