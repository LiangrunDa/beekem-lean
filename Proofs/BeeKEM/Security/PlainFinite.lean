module

public import Proofs.BeeKEM.Security.PlainStart
public import Proofs.BeeKEM.Security.PlainEnd
public import Proofs.BeeKEM.Security.RawTwin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} {A : Player P n m} {k : Nat}
    (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (queries : Game.QueryBound A (q+1))
    (room : Nat.clog 2 (q+2) < h)
    (scope : Scope (q := q) hh K e S A k)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v queries room independent

include scope in
theorem signed :
    let D := Raw.twin (programs (q := q) hh e fill k A pad)
    let R := supply S n m q h
    diff (rate (q := q) hh K e S A k) =
      2 * ((q+1 : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  rw [start fill pad v queries room scope]
  exact Raw.twin_signed (programs hh e fill k A pad) R
    (fun i ↦ prob hh e fill k A pad i S) independent (aligned hh e fill k A pad)
    (fun i ↦ row_step hh e fill k A pad i v)
    (fun i ↦ last hh e fill k A pad i S queries)

include scope in
theorem bound :
    let D := Raw.twin (programs (q := q) hh e fill k A pad)
    let R := supply S n m q h
    (generate m q h hh K e).controller.source.game.ki
        (law (draws S m q h) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro D R
  change |diff (rate (q := q) hh K e S A k)| ≤ _
  rw [start fill pad v queries room scope]
  exact Raw.twin_bound (programs hh e fill k A pad) R
    (fun i ↦ prob hh e fill k A pad i S) independent (aligned hh e fill k A pad)
    (fun i ↦ row_step hh e fill k A pad i v)
    (fun i ↦ last hh e fill k A pad i S queries)

theorem policy_bound (policy : Archive.Policy A) :
    let D := Raw.twin (programs (q := q) hh e fill k A pad)
    let R := supply S n m q h
    (generate m q h hh K e).controller.source.game.ki
        (law (draws S m q h) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) :=
  bound fill pad v queries room (scope_of_policy hh K e S k queries policy) independent

end Proofs.BeeKEM.Security.Live.Wide.Plain
