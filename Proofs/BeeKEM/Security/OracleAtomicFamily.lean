module

public import Proofs.BeeKEM.Security.OracleAtomicFix
public import Proofs.BeeKEM.Security.Asymptotic

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Atomic

open MeasureTheory
open scoped ENNReal

variable {X Y Z T : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    [Countable X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSingletonClass Y]
    [Countable Z] [MeasurableSingletonClass Z]
    [Countable T] [MeasurableSingletonClass T]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : Measure Z) [IsProbabilityMeasure π] (ρ : Measure T) [IsProbabilityMeasure ρ]

theorem fix_three (f : Bool → X × Y × Z × T → Bool) :
    ∃ x y z, μ {x} ≠ 0 ∧ ν {y} ≠ 0 ∧ π {z} ≠ 0 ∧
      gap (μ.prod (ν.prod (π.prod ρ))) f ≤ gap ρ (fun b t ↦ f b (x,y,z,t)) := by
  obtain ⟨x,hx,s⟩ := fix μ (ν.prod (π.prod ρ)) f
  obtain ⟨y,hy,t⟩ := fix ν (π.prod ρ) (fun b w ↦ f b (x,w))
  obtain ⟨z,hz,u⟩ := fix π ρ (fun b w ↦ f b (x,y,w))
  exact ⟨x,y,z,hx,hy,hz,s.trans (t.trans u)⟩

abbrev Class (A : Nat → Type) := (∀ z, A z) → Prop

variable {A : Nat → Type}

def Timed (cost : ∀ z, A z → Nat → Prop) (c : ∀ z, A z) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z, cost z (c z) (p z)

def Secure (rate : ∀ z, A z → ℝ) (cost : ∀ z, A z → Nat → Prop) (allowed : Class A) : Prop :=
  ∀ c, allowed c → Timed cost c → Negligible (fun z ↦ ENNReal.ofReal (rate z (c z)))

variable {rate : ∀ z, A z → ℝ} {cost : ∀ z, A z → Nat → Prop}
    {allowed : Class A} {p : Nat → Nat → ℝ}

theorem Secure.uniform (h : Secure rate cost allowed)
    (reduce : ∀ k : Nat → Nat, (∀ z, 1 ≤ k z) → ∃ c, allowed c ∧ Timed cost c ∧
      ∀ z, p z (k z) ≤ rate z (c z)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (p z k)) := by
  apply UniformSmall.iff_schedules.mpr
  intro k pos
  obtain ⟨c,ok,poly,le⟩ := reduce k pos
  exact (h c ok poly).mono fun z ↦ ENNReal.ofReal_le_ofReal (le z)

theorem Secure.mono {smaller : Class A} (h : Secure rate cost allowed)
    (sub : ∀ a, smaller a → allowed a) : Secure rate cost smaller :=
  fun a ha ↦ h a (sub a ha)

theorem secure_union {ι : Type*} {F : ι → Class A} :
    Secure rate cost (fun c ↦ ∃ i, F i c) ↔ ∀ i, Secure rate cost (F i) := by
  refine ⟨fun h i ↦ h.mono (fun _ x ↦ ⟨i,x⟩),?_⟩
  rintro h c ⟨i,hi⟩
  exact h i c hi

end Proofs.BeeKEM.Security.Oracle.Atomic
