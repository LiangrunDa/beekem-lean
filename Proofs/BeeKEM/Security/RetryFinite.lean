module

public import Proofs.BeeKEM.Security.RetryMixture

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

variable (J : Menus m q u L) (k : Nat) (hh : 0 < h)

def rawSet (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n)
    (i : Slot q) (r : Fin (u*L)) :=
  rawCells (plan J k r) hh e fill k A pad i (place r)

def flexSet (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q)
    (pad : Bits n) (i : Slot q) (r : Fin (u*L)) :=
  flexCells (plan J k r) hh enc fill k A pad i (place r)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < u)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))

include v room positive limit

theorem raw_start :
    (u : ℝ) * (diff (Plain.rate (q := q) hh K e S A k) -
      residual J k hh K e Data.unchanged S (fun _ ↦ A)) =
      ∑ i : Slot q, ∑ r : Fin (u*L), diff (prob (plan J k r) hh (plain e) fill k (fun _ ↦ A) pad i (place r) S 0) := by
  apply average positive
  intro s
  simpa only [plan,place,Equiv.symm_apply_apply] using
    Residual.raw_start fill pad v room limit
      (covered (J s) k hh K e Data.unchanged S (fun _ ↦ A) (fun _ ↦ limit) room)

include independent

theorem raw_signed :
    let D := grouped (rawSet J k hh e fill A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      residual J k hh K e Data.unchanged S (fun _ ↦ A) +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  refine unweight positive (show u * L = u * L from rfl) ?_
  rw [raw_start J k fill pad v room positive limit]
  exact grouped_signed (rawSet J k hh e fill A pad) R
    (fun i r ↦ prob (plan J k r) hh (plain e) fill k (fun _ ↦ A) pad i (place r) S)
    independent (fun i r ↦ aligned (plan J k r) hh e fill k A pad i (place r))
    (fun i r j b ↦ raw_step (plan J k r) hh e fill k A pad i (place r) j b v)
    (fun i r ↦ Select.last (plan J k r) hh (plain e) fill k (fun _ ↦ A) pad i (place r) S (fun _ ↦ limit))

theorem raw_bound :
    let D := grouped (rawSet J k hh e fill A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      |residual J k hh K e Data.unchanged S (fun _ ↦ A)| +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro D R
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [raw_signed J k fill pad v room positive independent limit]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse v room positive limit

theorem flex_start :
    (u : ℝ) * (diff (Derived.rate hh K e enc decode S A k) -
      residual J k hh K e (Derived.transform enc decode) S A) =
      ∑ i : Slot q, ∑ r : Fin (u*L), diff (prob (plan J k r) hh (derived enc) fill k A pad i (place r) S 0) := by
  apply average positive
  intro s
  simpa only [plan,place,Equiv.symm_apply_apply] using
    Residual.flex_start fill pad v room parse limit
      (covered (J s) k hh K e (Derived.transform enc decode) S A limit room)

include independent uniformKey

theorem flex_signed :
    let D := grouped (flexSet J k hh enc fill A pad)
    let R := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      residual J k hh K e (Derived.transform enc decode) S A +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  refine unweight positive (show u * L = u * L from rfl) ?_
  rw [flex_start J k fill pad v room positive parse limit]
  exact grouped_derived_signed (flexSet J k hh enc fill A pad) R
    (fun i r ↦ prob (plan J k r) hh (derived enc) fill k A pad i (place r) S)
    independent (fun i r j b ↦ flex_step (plan J k r) hh enc fill k A pad i (place r) j b v uniformKey)
    (fun i r ↦ Select.last (plan J k r) hh (derived enc) fill k A pad i (place r) S limit)

theorem flex_bound :
    let D := grouped (flexSet J k hh enc fill A pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      |residual J k hh K e (Derived.transform enc decode) S A| +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, flex_signed J k fill pad v room positive independent parse limit uniformKey]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
