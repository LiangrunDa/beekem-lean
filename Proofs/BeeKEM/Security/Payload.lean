module

public import Proofs.BeeKEM.Security.LayerPath
public import Proofs.BeeKEM.Security.IdealSecret

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch

open MeasureTheory
open IdealSecret (Bits)

variable {P : Suite} {W : Type} {n r : Nat}

structure Payload (P : Suite) (W : Type) (n : Nat) where
  count : Nat
  encode : Bits n ↪ P.SK
  length : P.SK → Nat
  fixed : ∀ x, length (encode x) = n
  parent : W → Public P count → P.PK
  observe : W → Public P count → Version P → Bits n → Bool

section Diagonal

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem Context.represents_self (D : Context P W) (ν : ∀ r, Measure (Tape P W r))
    (key : Bool) (meas : ∀ k m, MeasurableSet {t | D.accept k m t = true}) :
    Represents D (ν D.count) ν key {t | D.accept true true t = true}
      {t | D.accept key false t = true} := by
  let diag := fun t : Tape P W D.count ↦ (t, t)
  have md : Measurable diag := measurable_id.prodMk measurable_id
  refine ⟨meas _ _, meas _ _, meas, (ν D.count).map diag,
    ⟨measurable_fst, ?_⟩, ⟨measurable_snd, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst md]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd md]
    exact Measure.map_id
  · have agrees (k m : Bool) : MeasurableSet {z : Tape P W D.count × Tape P W D.count |
        D.accept k m z.1 = true ↔ D.accept k m z.2 = true} :=
      ((meas k m).preimage measurable_fst).iff ((meas k m).preimage measurable_snd)
    exact (ae_map_iff md.aemeasurable ((agrees true true).inter (agrees key false))).mpr
      (ae_of_all _ fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)

end Diagonal

namespace Payload

abbrev Seed (n : Nat) (W : Type) := (Bits n × Bits n) × W

variable (D : Payload P W n)

def context : Context P (Seed n W) where
  count := D.count
  parent w p := D.parent w.2 p
  message w _ m := D.encode (if m then w.1.1 else w.1.2)
  observe w p v := D.observe w.2 p v w.1.1

def route : Route P (Seed n W) where
  top := 0
  forward _ := D.context
  restore _ := D.context

theorem legal : D.route.Legal D.length D.count := by
  constructor
  · intro j hj
    refine ⟨le_rfl, D.context.se_length _ ?_⟩
    intro w p
    exact (D.fixed _).trans (D.fixed _).symm
  · intro j hj
    exact (Nat.not_lt_zero _ hj).elim

def run (b : Bool) (t : Tape P (Seed n W) D.count) : Bool :=
  D.observe t.1.2 (view t) (D.context.version true true t)
    (if b then t.1.1.1 else t.1.1.2)

def event (b : Bool) : Set (Tape P (Seed n W) D.count) := {t | D.run b t = true}

def swap : Tape P (Seed n W) r → Tape P (Seed n W) r :=
  Prod.map (Prod.map Prod.swap id) id

theorem real_accept (t : Tape P (Seed n W) D.count) :
    D.run true t = D.context.accept true true t := rfl

theorem swapped_accept (t : Tape P (Seed n W) D.count) :
    D.run false (swap t) = D.context.accept true false t := rfl

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
  (ρ : Measure W) (kg : Measure (Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable abbrev tapes (P : Suite) (n : Nat) [MeasurableSpace P.PK]
    [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (ρ : Measure W) (kg : Measure (Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins) :=
  law (P := P) (((IdealSecret.uniform n).prod (IdealSecret.uniform n)).prod ρ) kg dk enc

theorem represents
    (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true}) :
    Represents D.context (tapes P n ρ kg dk enc D.count) (tapes P n ρ kg dk enc) true
      (D.event true) (swap ⁻¹' D.event false) :=
  D.context.represents_self _ true meas

theorem presents
    (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true}) :
    D.route.Presents (tapes P n ρ kg dk enc D.count) (tapes P n ρ kg dk enc)
      (D.event true) (swap ⁻¹' D.event false) :=
  ⟨fun _ ↦ D.event true, fun _ ↦ swap ⁻¹' D.event false, rfl, rfl,
    D.represents ρ kg dk enc meas, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg] [IsProbabilityMeasure dk]
  [IsProbabilityMeasure enc]

theorem joint (x y : Bits n) (s : Set W) (a : Set (Pair P)) (b : Fin r → Set (Pair P))
    (d : Fin r → Set P.DK) (e : Fin r → Set P.Coins) :
    tapes P n ρ kg dk enc r
      ((({x} ×ˢ {y}) ×ˢ s) ×ˢ (a ×ˢ Set.univ.pi b) ×ˢ Set.univ.pi d ×ˢ Set.univ.pi e) =
      ((1 / 2 ^ n) * (1 / 2 ^ n) * ρ s) *
        ((kg a * ∏ i, kg (b i)) * ((∏ i, dk (d i)) * ∏ i, enc (e i))) := by
  rw [tapes, law_rect, Measure.prod_prod, Measure.prod_prod, IdealSecret.uniform_singleton,
    IdealSecret.uniform_singleton]

theorem swap_preserving (n r : Nat) :
    MeasurePreserving swap (tapes P n ρ kg dk enc r) (tapes P n ρ kg dk enc r) := by
  unfold tapes law
  exact (Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).prod
    (MeasurePreserving.id _)

theorem ideal_eq (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true}) :
    (tapes P n ρ kg dk enc D.count).real (swap ⁻¹' D.event false) =
      (tapes P n ρ kg dk enc D.count).real (D.event false) :=
  ((swap_preserving ρ kg dk enc n D.count).measureReal_preimage
    (meas true false).nullMeasurableSet).symm

theorem path (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true}) :
    let ν := tapes P n ρ kg dk enc
    Averaging.Path (hkr ν) (cpa ν) D.route.nike D.route.se 1
      ((ν D.count).real (D.event true)) ((ν D.count).real (D.event false)) := by
  have path := (D.presents ρ kg dk enc meas).path
  rw [D.ideal_eq ρ kg dk enc meas] at path
  exact path

theorem bound (meas : ∀ k m, MeasurableSet {t | D.context.accept k m t = true}) :
    let ν := tapes P n ρ kg dk enc
    |(ν D.count).real (D.event true) - (ν D.count).real (D.event false)| ≤
      Hybrid.gap (hkr ν) (D.context.nike true) + Hybrid.gap (cpa ν) D.context.se +
        Hybrid.gap (hkr ν) (D.context.nike false) := by
  obtain ⟨real, other⟩ := (D.represents ρ kg dk enc meas).probabilities
  rw [D.ideal_eq ρ kg dk enc meas] at other
  dsimp only
  rw [real, other]
  exact layer_bound _ D.context

theorem bound_discrete [Countable W] [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass W] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins] :
    let ν := tapes P n ρ kg dk enc
    |(ν D.count).real (D.event true) - (ν D.count).real (D.event false)| ≤
      Hybrid.gap (hkr ν) (D.context.nike true) + Hybrid.gap (cpa ν) D.context.se +
        Hybrid.gap (hkr ν) (D.context.nike false) :=
  D.bound ρ kg dk enc fun _ _ ↦ Set.Countable.measurableSet (Set.to_countable _)

end Payload
end Proofs.BeeKEM.Security.Batch
