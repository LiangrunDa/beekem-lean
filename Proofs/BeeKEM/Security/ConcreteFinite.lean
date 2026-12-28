module

public import Proofs.BeeKEM.Security.ConcreteLottery
public import Proofs.BeeKEM.Security.LotteryBudget
public import Proofs.BeeKEM.Security.PinsPositions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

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

include v room independent fixed

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))

include limit

theorem raw_pins (d : Nat) :
    let J := Pins.guess m q d k
    let D := grouped (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (((q+1)*2^d : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε :=
  raw_guarantee fill pad v room independent fixed (positive m q) (factor m q d)
    (Pins.sound m q d k) limit

theorem raw_finite :
    let J := guess m q (q-1) k
    let D := grouped (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|Residual.gap (q := q) (clear q k) hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (((q+1)*2^(q-1) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε := by
  intro J D R
  rw [Raw.oneBound_eq D R v.pair]
  apply raw_result v fixed room.le limit
  exact raw_budget k fill pad v room independent limit

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse limit uniformKey

theorem flex_pins (d : Nat) :
    let J := Pins.guess m q d k
    let D := grouped (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|Residual.gap J.ok hh K e (Derived.transform enc decode) S A k| +
      2 * (((q+1)*2^d : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε :=
  flex_guarantee fill pad v room independent fixed (positive m q) (factor m q d)
    (Pins.sound m q d k) parse limit uniformKey

theorem flex_finite :
    let J := guess m q (q-1) k
    let D := grouped (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|Residual.gap (clear q k) hh K e (Derived.transform enc decode) S A k| +
      2 * (((q+1)*2^(q-1) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε := by
  intro J D R
  rw [Flex.oneBound_eq D R v.pair]
  apply flex_result v fixed room.le limit
  exact flex_budget k fill pad v room independent parse limit uniformKey

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
