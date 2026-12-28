module

public import Proofs.BeeKEM.Security.SelectLevelsSharedReverse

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

open Registration

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open Concentration

variable (R : Transcript (User m) → Transcript (User m) → Prop)

noncomputable def jointRisk :=
  Couple.risk μ (Endpoint.run D f B k) R n

theorem joint_pressure : Couple.pressure (jointWeight hh K e f k A S) R ≤ jointRisk hh K e f k A S R :=
  Couple.pressure_le.mpr (Couple.risk_bound μ (Endpoint.run D f B k) R
    (fun b p ↦ Endpoint.measurable D f B k (fun _ ↦ p) b) n)

theorem joint_risk_le {p : Transcript (User m) → Prop} (sub : ∀ x y, R x y → p x ∨ p y) :
    jointRisk hh K e f k A S R ≤ 4 * (jointWeight hh K e f k A S).value p :=
  Couple.risk_le μ (Endpoint.run D f B k) R
    (fun b a ↦ Endpoint.measurable D f B k (fun _ ↦ a) b) n sub

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
