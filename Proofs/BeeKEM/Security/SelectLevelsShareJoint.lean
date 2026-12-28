module

public import Proofs.BeeKEM.Security.SelectLevelsShareAgreement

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

theorem joint_matches {I : Type} [Fintype I] (p : Transcript (User m) → Prop)
    (label : Transcript (User m) → I) :
    let r := matchRate μ (Endpoint.run D f B k) p label
    (jointWeight hh K e f k A S).together p label =
      active n (r true true + r false true + (r true false + r false false)) :=
  together_eq μ (Endpoint.run D f B k) p label
    (fun b u ↦ Endpoint.measurable D f B k (fun _ ↦ u) b) n

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
