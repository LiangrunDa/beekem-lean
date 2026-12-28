module

public import Proofs.BeeKEM.Security.SelectLevelsMixedBounds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "ε" => repeats S m q h
local notation "prob" => originalRate hh K e f k A S

noncomputable def mass (rates : Bool → ℝ) := ENNReal.ofReal (max (rates true) (rates false))

theorem mass_zero {rates : Bool → ℝ} (empty : ∀ b, rates b = 0) : mass rates = 0 := by
  simp [mass,empty]

variable (p r : Draw P m q h → Transcript (User m) → Prop)

theorem union_le (b : Bool)
    (ok : ∀ v, Function.Injective (table v.1) →
      v ∈ Endpoint.actual D f B k p b → v ∈ Endpoint.actual D f B k r b) :
    prob p b ≤ prob r b + (ε).toReal := by
  let bad := {x : Draw P m q h | ¬ Function.Injective (table x)}
  have eq : (μ).real (bad ×ˢ Set.univ) = (ε).toReal := by
    rw [Measure.real,law,Measure.prod_prod,measure_univ,mul_one]
    rfl
  rw [← eq]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro v hit
  by_cases inj : Function.Injective (table v.1)
  · exact .inl (ok v inj hit)
  exact .inr ⟨inj,Set.mem_univ _⟩

theorem signed (extra : Draw P m q h → Transcript (User m) → Prop)
    (ok : ∀ b v, Function.Injective (table v.1) →
      (v ∈ Endpoint.actual D f B k p b → v ∈ Endpoint.actual D f B k r b) ∧
      (v ∈ Endpoint.actual D f B k r b → v ∈ Endpoint.actual D f B k p b ∨
        v ∈ Endpoint.actual D f B k extra b)) :
    ENNReal.ofReal |diff (prob r) - diff (prob p)| ≤ ε + ε + mass (prob extra) := by
  have low (b : Bool) := union_le hh K e f k A S p r b fun v inj ↦ (ok b v inj).1
  have high (b : Bool) : prob r b ≤ prob p b + prob extra b + (ε).toReal := by
    refine (union_le hh K e f k A S r (fun x t ↦ p x t ∨ extra x t) b
      (fun v inj ↦ (ok b v inj).2)).trans ?_
    exact add_le_add_left (measureReal_union_le («μ» := μ) (Endpoint.actual D f B k p b)
      (Endpoint.actual D f B k extra b)) _
  let c := max (prob extra true) (prob extra false)
  have le : |diff (prob r) - diff (prob p)| ≤ (ε).toReal + (ε).toReal + c := by
    rw [diff,diff,abs_sub_le_iff]
    constructor
    · linarith only [high true,low false,show prob extra true ≤ c from le_max_left ..]
    linarith only [high false,low true,show prob extra false ≤ c from le_max_right ..]
  refine (ENNReal.ofReal_le_ofReal le).trans (ENNReal.ofReal_add_le.trans ?_)
  exact add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le
    ENNReal.ofReal_toReal_le)) le_rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
