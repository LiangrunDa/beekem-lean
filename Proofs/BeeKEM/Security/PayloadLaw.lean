module

public import Proofs.BeeKEM.Security.Payload
public import Proofs.BeeKEM.Security.Observable

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Payload

open MeasureTheory
open IdealSecret (Bits uniform)
open SingleChallenge (Coins)

private theorem insert_second {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (a : Measure X) (b : Measure Y) (c : Measure Z)
    [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun t : (X × Z) × Y ↦ ((t.1.1, t.2), t.1.2))
      ((a.prod c).prod b) ((a.prod b).prod c) :=
  ((measurePreserving_prodAssoc a b c).symm _).comp
    (((MeasurePreserving.id a).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc a c b))

variable {P : Suite} {n r : Nat} {Ω W : Type}

def lift (f : Ω → Tape P (Bits n × W) r) (i : Nat) (ω : Coins Ω (Bits n)) :
    Tape P (Seed n W) r :=
  ((((f ω.1).1.1, ω.2 i), (f ω.1).1.2), (f ω.1).2)

variable [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace P.PK]
  [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
  {μ : Measure Ω} {ρ : Measure W} {kg : Measure (Pair P)} {dk : Measure P.DK}
  {enc : Measure P.Coins} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure kg] [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]

theorem lift_preserving {f : Ω → Tape P (Bits n × W) r}
    (hf : MeasurePreserving f μ (law (P := P) ((uniform n).prod ρ) kg dk enc r)) (i : Nat) :
    MeasurePreserving (lift f i) (SingleChallenge.law μ (uniform n))
      (tapes P n ρ kg dk enc r) := by
  let rest := (kg.prod (Measure.pi fun _ : Fin r ↦ kg)).prod
    ((Measure.pi fun _ : Fin r ↦ dk).prod (Measure.pi fun _ : Fin r ↦ enc))
  have pair := hf.prod (measurePreserving_eval_infinitePi (fun _ : Nat ↦ uniform n) i)
  have outer := insert_second ((uniform n).prod ρ) (uniform n) rest
  have inner := (insert_second (uniform n) (uniform n) ρ).prod (MeasurePreserving.id rest)
  exact inner.comp (outer.comp pair)

variable (D : Payload P W n) {f : Ω → Tape P (Bits n × W) D.count}
  {X Y : Set (Coins Ω (Bits n))}

theorem lift_event
    (hf : MeasurePreserving f μ (law (P := P) ((uniform n).prod ρ) kg dk enc D.count))
    (i : Nat) (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true}) {b : Bool}
    (agree : ∀ᵐ ω ∂SingleChallenge.law μ (uniform n), ω ∈ X ↔ D.run b (lift f i ω) = true) :
    (SingleChallenge.law μ (uniform n)).real X =
      (tapes P n ρ kg dk enc D.count).real (D.event b) := by
  have event : MeasurableSet (D.event b) := by
    cases b
    · exact (meas true false).preimage (swap_preserving ρ kg dk enc n D.count).measurable
    · exact meas true true
  rw [← (lift_preserving hf i).measureReal_preimage event.nullMeasurableSet]
  exact measureReal_congr agree

theorem lift_path
    (hf : MeasurePreserving f μ (law (P := P) ((uniform n).prod ρ) kg dk enc D.count))
    (i : Nat) (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true})
    (real : ∀ᵐ ω ∂SingleChallenge.law μ (uniform n), ω ∈ X ↔ D.run true (lift f i ω) = true)
    (ideal : ∀ᵐ ω ∂SingleChallenge.law μ (uniform n), ω ∈ Y ↔ D.run false (lift f i ω) = true) :
    let ν := tapes P n ρ kg dk enc
    let σ := SingleChallenge.law μ (uniform n)
    Averaging.Path (hkr ν) (cpa ν) D.route.nike D.route.se 1 (σ.real X) (σ.real Y) := by
  dsimp only
  rw [D.lift_event hf i meas real, D.lift_event hf i meas ideal]
  exact D.path ρ kg dk enc meas

theorem lift_bound
    (hf : MeasurePreserving f μ (law (P := P) ((uniform n).prod ρ) kg dk enc D.count))
    (i : Nat) (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true})
    (real : ∀ᵐ ω ∂SingleChallenge.law μ (uniform n), ω ∈ X ↔ D.run true (lift f i ω) = true)
    (ideal : ∀ᵐ ω ∂SingleChallenge.law μ (uniform n), ω ∈ Y ↔ D.run false (lift f i ω) = true) :
    let ν := tapes P n ρ kg dk enc
    let σ := SingleChallenge.law μ (uniform n)
    |σ.real X - σ.real Y| ≤ Hybrid.gap (hkr ν) (D.context.nike true) +
      Hybrid.gap (cpa ν) D.context.se + Hybrid.gap (hkr ν) (D.context.nike false) := by
  dsimp only
  rw [D.lift_event hf i meas real, D.lift_event hf i meas ideal]
  exact D.bound ρ kg dk enc meas

end Proofs.BeeKEM.Security.Batch.Payload
