module

public import Proofs.BeeKEM.Security.LiveSparseRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Sparse

open MeasureTheory IdealSecret SingleChallenge Batch.Path AllowedTargets
open scoped ENNReal

variable {P : Suite} {n m q h L B R E : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {F : Plan m q L} (J : Sparse F B R E) {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} {k : Nat} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Original

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (scope : Original F hh K e S A k)
    (ok : J.targets.Scores (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k)

include v room independent limit scope ok

theorem raw_signed :
    let D := J.cells (rawCells F hh e fill k A pad)
    let s := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      2 * ((B*L : Nat) : ℝ) * R * h *
        (diff (Raw.testH D s) + diff (Raw.testE D s) + diff (Raw.testOut D s)) := by
  intro D s
  rw [raw_start fill pad v room limit scope,
    J.reduce fill pad (plain_matches e) v (fun _ ↦ limit) room
      (show Scope F hh K e Data.unchanged S (fun _ ↦ A) k from scope) ok]
  exact AllowedTargets.signed (combine (J.trim (rawCells F hh e fill k A pad))) s
    (combine (fun i r ↦ J.compact i r hh (plain e) fill k (fun _ ↦ A) pad S)) independent
    (fun _ _ _ ↦ aligned F hh e fill k A pad _ _ _ _)
    (fun _ j b ↦ J.jump _ _ hh (plain e) fill k (fun _ ↦ A) pad S j b
      (raw_step F hh e fill k A pad _ _ _ b v))
    (fun _ ↦ J.finish _ _ hh (plain e) fill k (fun _ ↦ A) pad S
      (last F hh (plain e) fill k (fun _ ↦ A) pad _ _ S (fun _ ↦ limit)))

theorem raw_bound :
    let D := J.cells (rawCells F hh e fill k A pad)
    let s := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      2 * ((B*L : Nat) : ℝ) * R * h *
        (|diff (Raw.testH D s)| + |diff (Raw.testE D s)| + |diff (Raw.testOut D s)|) := by
  intro D s
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [J.raw_signed fill pad v room independent limit scope ok, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * ((B*L : Nat) : ℝ) * R * h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Original

section Derived

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (scope : Scope F hh K e (Derived.transform enc decode) S A k)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (ok : J.targets.Scores (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k)

include v room independent parse limit scope uniformKey ok

theorem flex_signed :
    let D := J.cells (flexCells F hh enc fill k A pad)
    let s := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      2 * ((B*L : Nat) : ℝ) * R * h * (diff (Flex.testH D s) + diff (Flex.testE D s)) := by
  intro D s
  rw [flex_start fill pad v room parse limit scope,
    J.reduce fill pad (derived_matches enc parse) v limit room scope ok]
  exact AllowedTargets.derived_signed (combine (J.trim (flexCells F hh enc fill k A pad))) s
    (combine (fun i r ↦ J.compact i r hh (derived enc) fill k A pad S)) independent
    (fun _ j b ↦ J.jump _ _ hh (derived enc) fill k A pad S j b
      (flex_step F hh enc fill k A pad _ _ _ b v uniformKey))
    (fun _ ↦ J.finish _ _ hh (derived enc) fill k A pad S
      (last F hh (derived enc) fill k A pad _ _ S limit))

theorem flex_bound :
    let D := J.cells (flexCells F hh enc fill k A pad)
    let s := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      2 * ((B*L : Nat) : ℝ) * R * h * (|diff (Flex.testH D s)| + |diff (Flex.testE D s)|) := by
  intro D s
  rw [Derived.ki, J.flex_signed fill pad v room independent parse limit scope uniformKey ok,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((B*L : Nat) : ℝ) * R * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Derived

end Proofs.BeeKEM.Security.Live.Wide.Select.Sparse
