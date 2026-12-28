module

public import Proofs.BeeKEM.Security.SelectLevelsJournalSingle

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

theorem holdoutCheck_single {z a b r : Nat} (yes : holdoutCheck hh K e f k A S g i p z a b)
    (le : r ≤ 2*b+3) (c : Mixed.Seed m q g) :
    (z : ℝ≥0∞)^r * (jointWeight hh K e f k A S).value
      (fun t ↦ p t ∧ SharedSample.serves g k i c t) ≤ 1 :=
  SharedSample.lengths_single (v := Endpoint.run D f B k)
    (fun t u ↦ Endpoint.measurable D f B k (fun _ ↦ u) t) yes (Density.bits_pos m q g) le c

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
