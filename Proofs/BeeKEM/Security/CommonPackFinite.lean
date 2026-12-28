module

public import Proofs.BeeKEM.Security.CommonPackStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open AllowedTargets

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {J : Design m q k L M} {hh : 0 < h} {use : User m → Nat → Prop}
    (good : Sound J use) {C : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (R : Decoder P n m q h L B) (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : B = M * C)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include good v room positive size independent

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads use A)
    (ok : Conforms R (active J hh (plain e) fill (fun _ ↦ A) pad))
include limit reads ok

theorem raw_signed :
    let D := combine (original J R hh fill pad e A)
    let T := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k +
      2 * (C : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D T) + diff (Raw.testE D T) + diff (Raw.testOut D T)) := by
  intro D T
  refine divide positive size ?_
  rw [raw_start good fill pad v room limit]
  exact raw_sum T (fun r ↦ prob (cell J r) hh (plain e) fill k (fun _ ↦ A) pad S)
    independent (original J R hh fill pad e A) (fun i j b ↦ aligned J R hh fill pad j b ok i)
    (fun j b ↦ raw_step J R hh fill pad v j b ok)
    (fun r ↦ last (cell J r) hh (plain e) fill k (fun _ ↦ A) pad
      (good.includes r) (fun _ ↦ reads) S (fun _ ↦ limit))

theorem raw_bound :
    let D := combine (original J R hh fill pad e A)
    let T := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      |Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (C : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D T)| + |diff (Raw.testE D T)| + |diff (Raw.testOut D T)|) := by
  intro D T
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [raw_signed good R fill pad v room positive size independent limit reads ok]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (C : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads use (A t))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

    (ok : Conforms R (active J hh (derived enc) fill A pad))

include parse limit reads uniformKey ok

theorem flex_signed :
    let D := combine (exported J R hh fill pad enc A)
    let T := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      Residual.gap J.ok hh K e (Derived.transform enc decode) S A k +
      2 * (C : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D T) + diff (Flex.testE D T)) := by
  intro D T
  refine divide positive size ?_
  rw [flex_start good fill pad v room parse limit]
  exact flex_sum T (fun r ↦ prob (cell J r) hh (derived enc) fill k A pad S)
    independent (exported J R hh fill pad enc A) (fun j b ↦ flex_step J R hh fill pad v j b uniformKey ok)
    (fun r ↦ last (cell J r) hh (derived enc) fill k A pad (good.includes r) reads S limit)

theorem flex_bound :
    let D := combine (exported J R hh fill pad enc A)
    let T := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      |Residual.gap J.ok hh K e (Derived.transform enc decode) S A k| +
      2 * (C : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D T)| + |diff (Flex.testE D T)|) := by
  intro D T
  rw [Derived.ki, flex_signed good R fill pad v room positive size independent parse limit reads uniformKey ok]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (C : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
