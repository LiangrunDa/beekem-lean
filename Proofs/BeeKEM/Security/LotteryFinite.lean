module

public import Proofs.BeeKEM.Security.LotteryStart
public import Proofs.BeeKEM.Security.ResidualFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

theorem unweight {a g c : ℝ} {B Q : Nat} (positive : 0 < M) (size : L = M * B)
    (eq : (M : ℝ) * (a - g) = 2 * ((Q*L : Nat) : ℝ) * Q * h * c) :
    a = g + 2 * ((Q*B : Nat) : ℝ) * Q * h * c := by
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ (by positivity : (M : ℝ) ≠ 0)
  rw [eq, size]
  push_cast
  ring

variable (J : Design m q k L M) (hh : 0 < h)

def rawSet (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n)
    (i : Slot q) (r : Fin L) :=
  rawCells (plan J r) hh e fill k A pad i 1

def flexSet (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q)
    (pad : Bits n) (i : Slot q) (r : Fin L) :=
  flexCells (plan J r) hh enc fill k A pad i 1

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {J hh} {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (scope : Covered J hh K e Data.unchanged S (fun _ ↦ A))

include v room limit scope

theorem raw_start :
    (M : ℝ) * (diff (Plain.rate (q := q) hh K e S A k) -
      Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k) =
      ∑ i : Slot q, ∑ r : Fin L, diff (prob (plan J r) hh (plain e) fill k (fun _ ↦ A) pad i 1 S 0) := by
  have eq := start fill pad (plain_matches e) v (fun _ ↦ limit) room scope
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  exact eq

include independent positive size

theorem raw_signed :
    let D := grouped (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  refine unweight positive size ?_
  rw [raw_start fill pad v room limit scope]
  exact grouped_signed (rawSet J hh e fill A pad) R
    (fun i r ↦ prob (plan J r) hh (plain e) fill k (fun _ ↦ A) pad i 1 S)
    independent (fun i r ↦ aligned (plan J r) hh e fill k A pad i 1)
    (fun i r j b ↦ raw_step (plan J r) hh e fill k A pad i 1 j b v)
    (fun i r ↦ Select.last (plan J r) hh (plain e) fill k (fun _ ↦ A) pad i 1 S (fun _ ↦ limit))

theorem raw_bound :
    let D := grouped (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      |Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro D R
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [raw_signed fill pad v room positive size independent limit scope]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (scope : Covered J hh K e (Derived.transform enc decode) S A)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse v room limit scope

theorem flex_start :
    (M : ℝ) * (diff (Derived.rate hh K e enc decode S A k) -
      Residual.gap J.ok hh K e (Derived.transform enc decode) S A k) =
      ∑ i : Slot q, ∑ r : Fin L, diff (prob (plan J r) hh (derived enc) fill k A pad i 1 S 0) :=
  start fill pad (derived_matches enc parse) v limit room scope

include independent positive size uniformKey

theorem flex_signed :
    let D := grouped (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      Residual.gap J.ok hh K e (Derived.transform enc decode) S A k +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  refine unweight positive size ?_
  rw [flex_start fill pad v room parse limit scope]
  exact grouped_derived_signed (flexSet J hh enc fill A pad) R
    (fun i r ↦ prob (plan J r) hh (derived enc) fill k A pad i 1 S)
    independent (fun i r j b ↦ flex_step (plan J r) hh enc fill k A pad i 1 j b v uniformKey)
    (fun i r ↦ Select.last (plan J r) hh (derived enc) fill k A pad i 1 S limit)

theorem flex_bound :
    let D := grouped (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      |Residual.gap J.ok hh K e (Derived.transform enc decode) S A k| +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, flex_signed fill pad v room positive size independent parse limit scope uniformKey]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
