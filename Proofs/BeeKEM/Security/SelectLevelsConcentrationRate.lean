module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationWeighting

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "prob" => originalRate hh K e f k A S

open Registration

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

noncomputable def jointWeight : Concentration.Weights (Transcript (User m)) :=
  Concentration.both μ (Endpoint.run D f B k)
    (fun b p ↦ Endpoint.measurable D f B k (fun _ ↦ p) b) n

theorem joint_compare (p : Transcript (User m) → Prop) :
    let w := (jointWeight hh K e f k A S).value p
    let a := active n (mass (prob (fun _ ↦ p)))
    a ≤ w ∧ w ≤ a + a := by
  unfold mass originalRate
  simp only [measureReal_def,ENNReal.ofReal_max,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact Concentration.pair_compare μ (Endpoint.run D f B k) p

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
