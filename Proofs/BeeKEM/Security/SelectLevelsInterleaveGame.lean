module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveCalibrate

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

variable (g : Nat) (i : Slot q) (p : Transcript (User m) → Prop)

noncomputable def jointFit :=
  Empirical.rate μ (Endpoint.run D f B k) n k g i p

theorem joint_calibrated {gh : 0 < g} (ok : Empirical.Legal gh k i p) :
    Empirical.Calibrated (jointWeight hh K e f k A S) k g i p (jointFit hh K e f k A S g i p) :=
  Empirical.calibrated μ (v := Endpoint.run D f B k)
    (fun b u ↦ Endpoint.measurable D f B k (fun _ ↦ u) b) n ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
