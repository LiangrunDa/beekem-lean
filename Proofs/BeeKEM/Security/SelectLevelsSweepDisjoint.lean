module

public import Proofs.BeeKEM.Security.SelectLevelsSweepClose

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

theorem disjoint_rate (p r : Transcript (User m) → Prop)
    (apart : ∀ t, r t → ¬p t) (b : Bool) :
    prob (fun _ t ↦ p t ∨ r t) b = prob (fun _ ↦ p) b + prob (fun _ ↦ r) b := by
  have eq : Endpoint.actual D f B k (fun _ t ↦ p t ∨ r t) b =
      Endpoint.actual D f B k (fun _ ↦ p) b ∪ Endpoint.actual D f B k (fun _ ↦ r) b := rfl
  have dis : Disjoint (Endpoint.actual D f B k (fun _ ↦ p) b)
      (Endpoint.actual D f B k (fun _ ↦ r) b) :=
    Set.disjoint_left.mpr fun _ yes no ↦ apart _ no yes
  unfold originalRate
  rw [eq]
  exact measureReal_union dis (Endpoint.measurable D f B k (fun _ ↦ r) b)
    (measure_ne_top _ _) (measure_ne_top _ _)

theorem disjoint_diff (p r : Transcript (User m) → Prop) (apart : ∀ t, r t → ¬p t) :
    diff (prob (fun _ t ↦ p t ∨ r t)) =
      diff (prob (fun _ ↦ p)) + diff (prob (fun _ ↦ r)) := by
  rw [diff,disjoint_rate hh K e f k A S p r apart,disjoint_rate hh K e f k A S p r apart,
    diff,diff]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
