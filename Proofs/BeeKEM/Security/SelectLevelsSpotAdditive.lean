module

public import Proofs.BeeKEM.Security.SelectLevelsSpotLookup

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
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "prob" => originalRate hh K e f k A S

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

noncomputable def localGap (p : Transcript (User m) → Prop) : ℝ :=
  diff (prob (fun _ ↦ p))

theorem additive_gap : Family.Spot.Additive (localGap hh K e f k A S) := by
  refine ⟨?_,fun p r ↦ disjoint_diff hh K e f k A S p r⟩
  have zero (b : Bool) : prob (fun _ _ ↦ False) b = 0 := measureReal_empty
  rw [localGap,diff,zero,zero,sub_self]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
