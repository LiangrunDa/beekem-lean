module

public import Proofs.BeeKEM.Security.WideStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open _root_.Proofs.BeeKEM.Security.Wave

abbrev programs (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (q : Nat) : _root_.Proofs.BeeKEM.Security.Wave.Cells P (Side P n m q h) n h (count m q h) (q+1) :=
  program hh e fill k A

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

theorem identity :
    let B := programs hh e fill k A q
    let F := source S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k =
      |2 * ((q+1 : Nat) : ℝ)^2 * h * (diff (testH B F) + diff (testE B F)) +
        ((q+1 : Nat) : ℝ) * diff (testOut B F)| := by
  intro B F
  rw [start v fill queries height]
  exact congrArg abs (signed B F (rates hh e fill k A S q)
    (step hh e fill k A v) (last hh e fill k A v))

theorem bound :
    let B := programs hh e fill k A q
    let F := source S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ)^2 * h * (|diff (testH B F)| + |diff (testE B F)|) +
        ((q+1 : Nat) : ℝ) * |diff (testOut B F)| := by
  intro B F
  rw [start v fill queries height]
  exact _root_.Proofs.BeeKEM.Security.Wave.bound B F (rates hh e fill k A S q)
    (step hh e fill k A v) (last hh e fill k A v)

end Proofs.BeeKEM.Security.Live.Wide
