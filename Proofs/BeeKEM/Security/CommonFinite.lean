module

public import Proofs.BeeKEM.Security.CommonWeight
public import Proofs.BeeKEM.Security.LiveAllowedTargets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

theorem divide {a g c : ℝ} {B Q : Nat} (positive : 0 < M) (size : L = M * B)
    (eq : (M : ℝ) * (a - g) = 2 * (L : ℝ) * Q * h * c) :
    a = g + 2 * (B : ℝ) * Q * h * c := by
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ (by positivity : (M : ℝ) ≠ 0)
  rw [eq, size]
  push_cast
  ring

variable (J : Design m q k L M) (hh : 0 < h)

def rawSet (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n)
    (r : Fin L) :=
  rawCells (cell J r) hh e fill k A pad

def flexSet (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q)
    (pad : Bits n) (r : Fin L) :=
  flexCells (cell J r) hh enc fill k A pad

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {J hh} {use : User m → Nat → Prop} (good : Sound J use) {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads use A)

include good v room limit

theorem raw_start :
    (M : ℝ) * (diff (Plain.rate (q := q) hh K e S A k) -
      Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k) =
      ∑ r : Fin L, diff (prob (cell J r) hh (plain e) fill k (fun _ ↦ A) pad S 0) := by
  have eq := weighted (hh := hh) fill pad (plain_matches e) good v (fun _ ↦ limit) room
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  exact eq

include independent positive size reads

theorem raw_signed :
    let D := combine (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  refine divide positive size ?_
  rw [raw_start good fill pad v room limit]
  exact AllowedTargets.signed (rawSet J hh e fill A pad) R
    (fun r ↦ prob (cell J r) hh (plain e) fill k (fun _ ↦ A) pad S)
    independent (fun r ↦ aligned (cell J r) hh e fill k A pad)
    (fun r j b ↦ raw_step (cell J r) hh e fill k A pad j b v)
    (fun r ↦ last (cell J r) hh (plain e) fill k (fun _ ↦ A) pad
      (good.includes r) (fun _ ↦ reads) S (fun _ ↦ limit))

theorem raw_bound :
    let D := combine (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      |Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro D R
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [raw_signed good fill pad v room positive size independent limit reads]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads use (A t))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include good parse v room limit

theorem flex_start :
    (M : ℝ) * (diff (Derived.rate hh K e enc decode S A k) -
      Residual.gap J.ok hh K e (Derived.transform enc decode) S A k) =
      ∑ r : Fin L, diff (prob (cell J r) hh (derived enc) fill k A pad S 0) :=
  weighted fill pad (derived_matches enc parse) good v limit room

include independent positive size reads uniformKey

theorem flex_signed :
    let D := combine (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      Residual.gap J.ok hh K e (Derived.transform enc decode) S A k +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  refine divide positive size ?_
  rw [flex_start good fill pad v room parse limit]
  exact AllowedTargets.derived_signed (flexSet J hh enc fill A pad) R
    (fun r ↦ prob (cell J r) hh (derived enc) fill k A pad S)
    independent (fun r j b ↦ flex_step (cell J r) hh enc fill k A pad j b v uniformKey)
    (fun r ↦ last (cell J r) hh (derived enc) fill k A pad (good.includes r) reads S limit)

theorem flex_bound :
    let D := combine (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      |Residual.gap J.ok hh K e (Derived.transform enc decode) S A k| +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, flex_signed good fill pad v room positive size independent parse limit reads uniformKey]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
