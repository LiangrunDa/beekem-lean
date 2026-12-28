module

public import Proofs.BeeKEM.Security.ConcreteGame
public import Proofs.BeeKEM.Security.ConcreteTests
public import Proofs.BeeKEM.Security.RetryCompare
public import Proofs.BeeKEM.Security.RetryFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

theorem abs_residual_bound {x y ρ : ℝ} (close : |x-y| ≤ ρ) : |x| ≤ |y| + ρ := by
  calc
    |x| = |y + (x - y)| := by rw [add_sub_cancel]
    _ ≤ |y| + |x - y| := abs_add_le _ _
    _ ≤ |y| + ρ := add_le_add le_rfl close

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

variable (J : Menus m q u L) (positive : 0 < u)
    {ρ : ℝ} (C : Menu m q w) (pos : 0 < a) (rep : 0 < r)

include v room independent fixed

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))

include limit

include positive in
theorem raw_approx
    (close : |residual J k hh K e Data.unchanged S (fun _ ↦ A) -
      Residual.gap (q := q) (clear q k) hh K e Data.unchanged S (fun _ ↦ A) k| ≤ ρ) :
    let D := grouped (rawSet J k hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|Residual.gap (q := q) (clear q k) hh K e Data.unchanged S (fun _ ↦ A) k| + ρ +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε := by
  intro D R
  rw [Raw.oneBound_eq D R v.pair]
  apply raw_result v fixed room.le limit
  exact (raw_bound J k fill pad v room positive independent limit).trans
    (add_le_add (abs_residual_bound close) le_rfl)

theorem raw_guarantee
    (rich : Abundant C k (generate m q h hh K e) Data.unchanged
      (fun _ ↦ A) (draws S m q h) a) :
    let J := table C (Nat.mul_pos pos rep)
    let D := grouped (rawSet J k hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|Residual.gap (q := q) (clear q k) hh K e Data.unchanged S (fun _ ↦ A) k| + delta q r +
      2 * (((q+1)*(a*r) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε :=
  raw_approx fill pad v room independent fixed _ (total C (a*r)) limit
    (compare C k _ _ _ _ pos rep rich)

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse limit uniformKey

include positive in
theorem flex_approx
    (close : |residual J k hh K e (Derived.transform enc decode) S A -
      Residual.gap (q := q) (clear q k) hh K e (Derived.transform enc decode) S A k| ≤ ρ) :
    let D := grouped (flexSet J k hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|Residual.gap (q := q) (clear q k) hh K e (Derived.transform enc decode) S A k| + ρ +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε := by
  intro D R
  rw [Flex.oneBound_eq D R v.pair]
  apply flex_result v fixed room.le limit
  exact (flex_bound J k fill pad v room positive independent parse limit uniformKey).trans
    (add_le_add (abs_residual_bound close) le_rfl)

theorem flex_guarantee
    (rich : Abundant C k (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) (draws S m q h) a) :
    let J := table C (Nat.mul_pos pos rep)
    let D := grouped (flexSet J k hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|Residual.gap (q := q) (clear q k) hh K e (Derived.transform enc decode) S A k| + delta q r +
      2 * (((q+1)*(a*r) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε :=
  flex_approx fill pad v room independent fixed _ (total C (a*r)) parse limit uniformKey
    (compare C k _ _ _ _ pos rep rich)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
