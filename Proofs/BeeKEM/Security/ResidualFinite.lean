module

public import Proofs.BeeKEM.Security.ResidualStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (F : Plan m q L) (ok : Rule m) (hh : 0 < h)

def rawSet (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m) (pad : Bits n)
    (i : Slot q) (r : Fin L) :=
  rawCells (splitPlan F ok) hh e fill k A pad i r.succ

def flexSet (enc : P.DK → Bits n) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (pad : Bits n) (i : Slot q) (r : Fin L) :=
  flexCells (splitPlan F ok) hh enc fill k A pad i r.succ

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

noncomputable def gap (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat) : ℝ :=
  diff (rate ok (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k (draws S m q h))

variable {F ok hh} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} {k : Nat} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (scope : Covered F ok hh K e Data.unchanged S (fun _ ↦ A) k)

include v room limit scope

theorem raw_start :
    diff (Plain.rate (q := q) hh K e S A k) =
      gap (q := q) ok hh K e Data.unchanged S (fun _ ↦ A) k +
      ∑ i : Slot q, ∑ r : Fin L, diff (prob (splitPlan F ok) hh (plain e) fill k (fun _ ↦ A) pad i r.succ S 0) := by
  have eq := start fill pad (plain_matches e) v (fun _ ↦ limit) room
    (show Covered F ok hh K e Data.unchanged S (fun _ ↦ A) k from scope)
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  exact eq

include independent

theorem raw_signed :
    let D := grouped (rawSet F ok hh e fill k A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      gap (q := q) ok hh K e Data.unchanged S (fun _ ↦ A) k +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  rw [raw_start fill pad v room limit scope]
  congr 1
  exact grouped_signed (rawSet F ok hh e fill k A pad) R
    (fun i r ↦ prob (splitPlan F ok) hh (plain e) fill k (fun _ ↦ A) pad i r.succ S)
    independent (fun i r ↦ aligned (splitPlan F ok) hh e fill k A pad i r.succ)
    (fun i r j b ↦ raw_step (splitPlan F ok) hh e fill k A pad i r.succ j b v)
    (fun i r ↦ Select.last (splitPlan F ok) hh (plain e) fill k (fun _ ↦ A) pad i r.succ S (fun _ ↦ limit))

theorem raw_bound :
    let D := grouped (rawSet F ok hh e fill k A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      |gap (q := q) ok hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro D R
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [raw_start fill pad v room limit scope]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact grouped_bound (rawSet F ok hh e fill k A pad) R
    (fun i r ↦ prob (splitPlan F ok) hh (plain e) fill k (fun _ ↦ A) pad i r.succ S)
    independent (fun i r ↦ aligned (splitPlan F ok) hh e fill k A pad i r.succ)
    (fun i r j b ↦ raw_step (splitPlan F ok) hh e fill k A pad i r.succ j b v)
    (fun i r ↦ Select.last (splitPlan F ok) hh (plain e) fill k (fun _ ↦ A) pad i r.succ S (fun _ ↦ limit))

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (scope : Covered F ok hh K e (Derived.transform enc decode) S A k)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse v room limit scope

theorem flex_start :
    diff (Derived.rate hh K e enc decode S A k) =
      gap ok hh K e (Derived.transform enc decode) S A k +
      ∑ i : Slot q, ∑ r : Fin L, diff (prob (splitPlan F ok) hh (derived enc) fill k A pad i r.succ S 0) :=
  start fill pad (derived_matches enc parse) v limit room scope

include independent uniformKey

theorem flex_signed :
    let D := grouped (flexSet F ok hh enc fill k A pad)
    let R := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      gap ok hh K e (Derived.transform enc decode) S A k +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  rw [flex_start fill pad v room parse limit scope]
  congr 1
  exact grouped_derived_signed (flexSet F ok hh enc fill k A pad) R
    (fun i r ↦ prob (splitPlan F ok) hh (derived enc) fill k A pad i r.succ S)
    independent (fun i r j b ↦ flex_step (splitPlan F ok) hh enc fill k A pad i r.succ j b v uniformKey)
    (fun i r ↦ Select.last (splitPlan F ok) hh (derived enc) fill k A pad i r.succ S limit)

theorem flex_bound :
    let D := grouped (flexSet F ok hh enc fill k A pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      |gap ok hh K e (Derived.transform enc decode) S A k| +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, flex_start fill pad v room parse limit scope]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact grouped_derived_bound (flexSet F ok hh enc fill k A pad) R
    (fun i r ↦ prob (splitPlan F ok) hh (derived enc) fill k A pad i r.succ S)
    independent (fun i r j b ↦ flex_step (splitPlan F ok) hh enc fill k A pad i r.succ j b v uniformKey)
    (fun i r ↦ Select.last (splitPlan F ok) hh (derived enc) fill k A pad i r.succ S limit)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
