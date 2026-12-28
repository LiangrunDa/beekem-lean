module

public import Proofs.BeeKEM.Security.ActiveLaw
public import Proofs.BeeKEM.Security.PayloadLaw
public import Proofs.BeeKEM.Security.Reduction

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory
open IdealSecret (Bits uniform)

namespace Averaging

open Finset

theorem one_layer_bound {B C : Type*} {p q : Nat → ℝ} {c : Nat}
    {H : B → Bool → ℝ} {E : C → Bool → ℝ} {u : Plan B} {v : Plan C}
    (paths : ∀ i < c, Path H E (u i) (v i) 1 (p i) (q i)) :
    |∑ i ∈ range c, (p i - q i)| ≤ 2 * (c : ℝ) *
      (Hybrid.gap (Averaging.uniform H c 1 (fun _ ↦ 1)) u +
        Hybrid.gap (Averaging.uniform E c 1 (fun _ ↦ 1)) v) := by
  let h := fun _ : Nat ↦ 1
  let a := Averaging.uniform H c 1 h u
  let b := Averaging.uniform E c 1 h v
  have signed : (∑ i ∈ range c, (p i - q i)) = 2 * (c : ℝ) *
      ((a true - a false) + (b true - b false)) := by
    have first := uniform_signed H c 1 h u
    have second := uniform_signed E c 1 h v
    rw [Nat.cast_one, mul_one] at first second
    rw [mul_add, first, second, ← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ (paths i (mem_range.mp hi)).signed le_rfl
  rw [signed, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Averaging

namespace Batch.Payload

variable {Ω W : Type} {P : Suite} {n r s : Nat}

def castInput (eq : s = r) (f : Ω → Tape P (Bits n × W) r) :
    Ω → Tape P (Bits n × W) s := eq.symm ▸ f

def hkrSampler (c : Nat) (I : Nat → Payload P W n) : Averaging.Sampler (HKR P (Seed n W)) :=
  ⟨c, 1, fun _ ↦ 1, fun i ↦ (I i).route.nike⟩

def cpaSampler (c : Nat) (I : Nat → Payload P W n) : Averaging.Sampler (CPA P (Seed n W)) :=
  ⟨c, 1, fun _ ↦ 1, fun i ↦ (I i).route.se⟩

variable [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace P.PK]
  [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
  {μ : Measure Ω} {ρ : Measure W} {kg : Measure (Pair P)} {dk : Measure P.DK}
  {enc : Measure P.Coins}

theorem cast_preserving {f : Ω → Tape P (Bits n × W) r} (eq : s = r)
    (hf : MeasurePreserving f μ (law (P := P) ((uniform n).prod ρ) kg dk enc r)) :
    MeasurePreserving (castInput eq f) μ (law (P := P) ((uniform n).prod ρ) kg dk enc s) := by
  subst s
  exact hf

end Batch.Payload

namespace Controller

open Batch.Payload

variable {U Ω S R W : Type} [DecidableEq U] {P : Suite} {n c k l : Nat}
  {D : Controller U Ω S R P n} {A : Game.Player U (Reply n R)}
  [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem ki_active_paths {ν : ∀ r, Measure (Batch.Tape P (Seed n W) r)}
    (σ : Measure (SingleChallenge.Coins Ω (Bits n))) [IsFiniteMeasure σ]
    (budget : D.source.game.Budget A c l) (hk : 1 ≤ k) (I : Nat → Batch.Payload P W n)
    (paths : ∀ i < c, Averaging.Path (Batch.hkr ν) (Batch.cpa ν)
      (I i).route.nike (I i).route.se 1 (σ.real (D.activeEvent A c k i true))
        (σ.real (D.activeEvent A c k i false))) :
    D.source.game.ki σ A k ≤ 2 * (c : ℝ) *
      ((hkrSampler c I).gap (Batch.hkr ν) + (cpaSampler c I).gap (Batch.cpa ν)) := by
  rw [ki_active_sum σ budget hk]
  exact Averaging.one_layer_bound (p := fun i ↦ σ.real (D.activeEvent A c k i true))
    (q := fun i ↦ σ.real (D.activeEvent A c k i false))
    (u := fun i ↦ (I i).route.nike) (v := fun i ↦ (I i).route.se) paths

variable {μ : Measure Ω} {ρ : Measure W} {kg : Measure (Batch.Pair P)} {dk : Measure P.DK}
  {enc : Measure P.Coins} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure kg] [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]
  {f : Ω → Batch.Tape P (Bits n × W) 1}

theorem ki_active_payload (budget : D.source.game.Budget A c l) (hk : 1 ≤ k)
    (I : Nat → Batch.Payload P W n) (count : ∀ i, (I i).count = 1)
    (hf : MeasurePreserving f μ (Batch.law (P := P) ((uniform n).prod ρ) kg dk enc 1))
    (meas : ∀ i < c, ∀ a b, MeasurableSet {t | (I i).context.accept a b t = true})
    (agree : ∀ i < c, ∀ b, ∀ᵐ ω ∂SingleChallenge.law μ (uniform n),
      ω ∈ D.activeEvent A c k i b ↔ (I i).run b (lift (castInput (count i) f) i ω) = true) :
    let ν := tapes P n ρ kg dk enc
    D.source.game.ki (SingleChallenge.law μ (uniform n)) A k ≤ 2 * (c : ℝ) *
      ((hkrSampler c I).gap (Batch.hkr ν) + (cpaSampler c I).gap (Batch.cpa ν)) := by
  apply ki_active_paths _ budget hk I
  intro i hi
  exact (I i).lift_path (cast_preserving (count i) hf) i (meas i hi)
    (agree i hi true) (agree i hi false)

theorem ki_active_payload_discrete [Countable W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass W]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (budget : D.source.game.Budget A c l) (hk : 1 ≤ k)
    (I : Nat → Batch.Payload P W n) (count : ∀ i, (I i).count = 1)
    (hf : MeasurePreserving f μ (Batch.law (P := P) ((uniform n).prod ρ) kg dk enc 1))
    (agree : ∀ i < c, ∀ b, ∀ᵐ ω ∂SingleChallenge.law μ (uniform n),
      ω ∈ D.activeEvent A c k i b ↔ (I i).run b (lift (castInput (count i) f) i ω) = true) :
    let ν := tapes P n ρ kg dk enc
    D.source.game.ki (SingleChallenge.law μ (uniform n)) A k ≤ 2 * (c : ℝ) *
      ((hkrSampler c I).gap (Batch.hkr ν) + (cpaSampler c I).gap (Batch.cpa ν)) :=
  ki_active_payload budget hk I count hf (fun _ _ _ _ ↦ (Set.to_countable _).measurableSet) agree

end Controller
end Proofs.BeeKEM.Security
