module

public import Proofs.BeeKEM.Security.WideTerminal
public import Proofs.BeeKEM.Security.WideStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {K : Keys P} {e : P.SK ↪ Bits n} {A : Player P n m} {k : Nat}
    {hh : 0 < h} {S : Sources P Unit}
    (v : Two.Consistent S K) (fill : P.SK) (queries : Game.QueryBound A (q+1))
    (height : ∀ᵐ x ∂draws S m q h, Height hh K e A k x)
include v queries height

theorem linear_start :
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k =
      |diff (prob hh e fill k A S q 0)| := by
  rw [start v fill queries height, prob_sum hh e fill k A S queries]

theorem linear_identity :
    let D := rowTest hh e fill k A q
    let F := rootTest hh e fill k A q
    let R := source S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k =
      |2 * ((q+1 : Nat) : ℝ) * h * (diff (Linear.testH D R) + diff (Linear.testE D R)) +
        ((q+1 : Nat) : ℝ) * diff (Linear.testOut F R)| := by
  intro D F R
  rw [linear_start v fill queries height]
  exact congrArg abs (Linear.signed D F R (prob hh e fill k A S q)
    (row_step hh e fill k A v) (terminal_sum hh e fill k A v queries))

theorem linear_bound :
    let D := rowTest hh e fill k A q
    let F := rootTest hh e fill k A q
    let R := source S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * h * (|diff (Linear.testH D R)| + |diff (Linear.testE D R)|) +
        ((q+1 : Nat) : ℝ) * |diff (Linear.testOut F R)| := by
  intro D F R
  rw [linear_start v fill queries height]
  exact Linear.bound D F R (prob hh e fill k A S q)
    (row_step hh e fill k A v) (terminal_sum hh e fill k A v queries)

end Proofs.BeeKEM.Security.Live.Wide
