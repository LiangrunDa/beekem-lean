module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleAbove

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

def sampleCheck (z a b : Nat) :=
  SharedSample.Separated μ (Endpoint.run D f B k) n p
    (SharedSample.serves g k i) (Density.bits m q g) z a b

theorem sampleCheck_of_relative {z a b : Nat}
    (low : SharedSample.Relative (jointWeight hh K e f k A S) p
      (SharedSample.serves g k i) z a b) :
    sampleCheck hh K e f k A S g i p z a b :=
  SharedSample.separated_of_relative
    (v := Endpoint.run D f B k) (fun t u ↦ Endpoint.measurable D f B k (fun _ ↦ u) t)
    (Density.seed_lt m q g).le (Density.bits_pos m q g) low

theorem sampleCheck_bound {z a b : Nat} (yes : sampleCheck hh K e f k A S g i p z a b)
    (c : Mixed.Seed m q g) :
    (z : ℝ≥0∞)^b * (jointWeight hh K e f k A S).value
      (fun t ↦ p t ∧ SharedSample.serves g k i c t) ≤
        2 * (jointWeight hh K e f k A S).value p :=
  (SharedSample.Separated.bounds
    (fun t u ↦ Endpoint.measurable D f B k (fun _ ↦ u) t) yes (Density.bits_pos m q g)).2 c

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
