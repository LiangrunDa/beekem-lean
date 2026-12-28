module

public import Proofs.BeeKEM.Security.CommonRouteFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable {J : X → Design m q k L M}
variable [Countable X]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {R : Branch P m q h X} {hh : 0 < h} {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (stable : Uniform R J)

variable {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room positive size independent stable fixed

section Original

variable {A : Player P n m} {pick : Fin L → RawPick P m q h X}
    (limit : Game.QueryBound A (q+1)) (reads : Reads R J S (fun _ ↦ A))
    (choose : ∀ r, RawMatch R (branch J r) K (pick r))

include limit reads choose

theorem raw_guarantee :
    let D := combine (rawSet J pick hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|gap R J S (fun _ ↦ A) hh K e Data.unchanged| +
        2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε := by
  intro D S'
  apply raw_result v fixed room.le limit
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [original fill pad v room positive size independent stable limit reads choose, Raw.oneBound_eq D S' v.pair]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem raw_full
    (yes : Full R J (generate m q h hh K e) Data.unchanged (fun _ ↦ A) S) :
    let D := combine (rawSet J pick hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε := by
  have eq := gap_zero R J S (fun _ ↦ A) yes
  simpa only [eq, abs_zero, zero_add] using
    raw_guarantee (hh := hh) (e := e) fill pad v room positive size independent stable fixed limit reads choose

end Original

section DerivedOutput

variable {A : Derived.Tagged P n m q} {pick : Fin L → FlexPick P m q h X}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (reads : Reads R J S A)
    (choose : ∀ r, FlexMatch R (branch J r) K (pick r))

include parse uniformKey limit reads choose

theorem flex_guarantee :
    let D := combine (flexSet J pick hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|gap R J S A hh K e (Derived.transform enc decode)| +
        2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε := by
  intro D S'
  apply flex_result v fixed room.le limit
  change |diff (Derived.rate hh K e enc decode S A k)| ≤ _
  rw [exported fill pad v room positive size independent stable parse uniformKey limit reads choose, Flex.oneBound_eq D S' v.pair]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact abs_add_le _ _

theorem flex_full
    (yes : Full R J (generate m q h hh K e) (Derived.transform enc decode) A S) :
    let D := combine (flexSet J pick hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε := by
  have eq := gap_zero R J S A yes
  simpa only [eq, abs_zero, zero_add] using
    flex_guarantee (hh := hh) fill pad v room positive size independent stable fixed parse uniformKey limit reads choose

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
