module

public import Proofs.BeeKEM.Security.ConcreteScore
public import Proofs.BeeKEM.Security.WideCorrectBudget
public import Proofs.BeeKEM.Security.WideCorrectDerived
public import Proofs.BeeKEM.Security.LiveTaggedFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def OriginalResult (q : Nat) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (A : Player P n m) (k : Nat) (d : ℝ) (ε : ℝ≥0∞) : Prop :=
  let D := (generate m q h hh K e).controller
  D.source.game.Guarantee (law (draws S m q h) (uniform n)) A k
    (fun w ↦ {ω | ¬ (D.final A k w ω).Correct}) d
    ((((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε)

def DerivedResult (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat) (d : ℝ) (ε : ℝ≥0∞) : Prop :=
  let D := generate m q h hh K e
  let f := Derived.transform enc decode
  ((D.derived f).tagged Derived.tags).game.Guarantee
    (law (draws S m q h) (uniform n)) (Tag.compile A) k
    (fun w ↦ {ω | ¬ (D.derivedFinal f (A (Derived.tags ω.1)) k w ω).Correct}) d
    ((((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε)

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {k : Nat} {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} {S : Sources P Unit}
    {ε : ℝ≥0∞} {d : ℝ} (v : Two.Consistent S K)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (room : Nat.clog 2 (q+2) ≤ h)

include v fixed room

theorem raw_result {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (ki : (generate m q h hh K e).controller.source.game.ki
      (law (draws S m q h) (uniform n)) A k ≤ d) :
    OriginalResult q hh K e S A k d ε := by
  refine Game.guarantee ?_ ki ?_
  · exact (generate m q h hh K e).controller.source.measurable_accept A k _ _
  · exact failure_of_queries hh v e fixed limit room k

theorem flex_result {A : Derived.Tagged P n m q} {enc : P.DK → Bits n}
    {decode : Bits n → P.SK} (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (ki : Derived.ki hh K e enc decode S A k ≤ d) :
    DerivedResult hh K e enc decode S A k d ε := by
  let D := generate m q h hh K e
  let f : Transform (Draw P m q h) n := Derived.transform enc decode
  apply Game.guarantee
  · exact ((D.derived f).tagged Derived.tags).measurable_accept _ _ _ _
  · simpa only [Game.ki, Game.outputProb, Source.compiled_run, Derived.ki,
      Derived.rate, Data.derivedEvent, diff] using ki
  · intro w
    simp only [Source.compiled_run]
    exact derived_failure_of_queries hh v e fixed f (fun x ↦ A (Derived.tags x))
      (fun _ ↦ limit _) room k w

end Proofs.BeeKEM.Security.Live.Wide
