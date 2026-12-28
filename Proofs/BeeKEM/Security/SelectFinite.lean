module

public import Proofs.BeeKEM.Security.SelectStart
public import Proofs.BeeKEM.Security.SelectEnd
public import Proofs.BeeKEM.Security.SelectRate
public import Proofs.BeeKEM.Security.SelectPartitionBound
public import Proofs.BeeKEM.Security.PlainStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {F : Plan m q L} {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} {k : Nat} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (scope : Original F hh K e S A k)

include v room limit scope

theorem raw_start :
    diff (Plain.rate (q := q) hh K e S A k) =
      ∑ i, ∑ r, diff (prob F hh (plain e) fill k (fun _ ↦ A) pad i r S 0) := by
  have eq := start fill pad (plain_matches e) v (fun _ ↦ limit) room
    (show Scope F hh K e Data.unchanged S (fun _ ↦ A) k from scope)
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  exact eq

include independent

theorem raw_signed :
    let D := grouped (rawCells F hh e fill k A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  rw [raw_start fill pad v room limit scope]
  exact grouped_signed (rawCells F hh e fill k A pad) R
    (fun i r ↦ prob F hh (plain e) fill k (fun _ ↦ A) pad i r S)
    independent (aligned F hh e fill k A pad)
    (fun i r j b ↦ raw_step F hh e fill k A pad i r j b v)
    (fun i r ↦ last F hh (plain e) fill k (fun _ ↦ A) pad i r S (fun _ ↦ limit))

theorem raw_bound :
    let D := grouped (rawCells F hh e fill k A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro D R
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [raw_start fill pad v room limit scope]
  exact grouped_bound (rawCells F hh e fill k A pad) R
    (fun i r ↦ prob F hh (plain e) fill k (fun _ ↦ A) pad i r S)
    independent (aligned F hh e fill k A pad)
    (fun i r j b ↦ raw_step F hh e fill k A pad i r j b v)
    (fun i r ↦ last F hh (plain e) fill k (fun _ ↦ A) pad i r S (fun _ ↦ limit))

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (scope : Scope F hh K e (Derived.transform enc decode) S A k)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse v room limit scope

theorem flex_start :
    diff (Derived.rate hh K e enc decode S A k) =
      ∑ i, ∑ r, diff (prob F hh (derived enc) fill k A pad i r S 0) :=
  start fill pad (derived_matches enc parse) v limit room scope

include independent uniformKey

theorem flex_signed :
    let D := grouped (flexCells F hh enc fill k A pad)
    let R := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  rw [flex_start fill pad v room parse limit scope]
  exact grouped_derived_signed (flexCells F hh enc fill k A pad) R
    (fun i r ↦ prob F hh (derived enc) fill k A pad i r S)
    independent (fun i r j b ↦ flex_step F hh enc fill k A pad i r j b v uniformKey)
    (fun i r ↦ last F hh (derived enc) fill k A pad i r S limit)

theorem flex_bound :
    let D := grouped (flexCells F hh enc fill k A pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, flex_start fill pad v room parse limit scope]
  exact grouped_derived_bound (flexCells F hh enc fill k A pad) R
    (fun i r ↦ prob F hh (derived enc) fill k A pad i r S)
    independent (fun i r j b ↦ flex_step F hh enc fill k A pad i r j b v uniformKey)
    (fun i r ↦ last F hh (derived enc) fill k A pad i r S limit)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select
