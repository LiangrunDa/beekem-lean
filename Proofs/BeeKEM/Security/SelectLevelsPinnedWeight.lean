module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Agreement
open Phase.Private.Single
variable {U Y Ω : Type} [DecidableEq U] {k : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

theorem weight (F : Test (User m)) {p : Transcript (User m) → Prop}
    (pos : ∀ t, p t → t.guess = true) :
    (Replay.jointWeight hh K e f k (fun ids ↦ wrap F (A ids)) S).value p =
      (Replay.jointWeight hh K e f k A S).value (fun t ↦ p t ∧ (F t).value = true) := by
  simp only [Replay.jointWeight,Concentration.both,Concentration.pair]
  rw [selected _ _ _ F k pos true,selected _ _ _ F k pos false]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter
