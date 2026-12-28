module

public import Proofs.BeeKEM.Security.ConcreteGame
public import Proofs.BeeKEM.Security.ConcreteTests
public import Proofs.BeeKEM.Security.LotteryFinite
public import Proofs.BeeKEM.Security.LotteryWallet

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

variable {J : Design m q k L M} {B : Nat} (positive : 0 < M) (size : L = M * B)
    (good : Sound J)

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))

include v room independent positive size good limit

theorem raw_identity :
    let D := grouped (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneSum D R := by
  intro D R
  rw [Raw.oneSum_eq D R v.pair]
  exact raw_signed fill pad v room positive size independent
    limit (good.covered hh K e _ S _ (fun _ ↦ limit) room)

include fixed in
theorem raw_guarantee :
    let D := grouped (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε := by
  intro D R
  rw [Raw.oneBound_eq D R v.pair]
  apply raw_result v fixed room.le limit
  exact raw_bound fill pad v room positive size independent
    limit (good.covered hh K e _ S _ (fun _ ↦ limit) room)

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include v room independent positive size good parse limit uniformKey

theorem flex_identity :
    let D := grouped (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      Residual.gap J.ok hh K e (Derived.transform enc decode) S A k +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneSum D R := by
  intro D R
  rw [Flex.oneSum_eq D R v.pair]
  exact flex_signed fill pad v room positive size independent
    parse limit (good.covered hh K e _ S _ limit room) uniformKey

include fixed in
theorem flex_guarantee :
    let D := grouped (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|Residual.gap J.ok hh K e (Derived.transform enc decode) S A k| +
      2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε := by
  intro D R
  rw [Flex.oneBound_eq D R v.pair]
  apply flex_result v fixed room.le limit
  exact flex_bound fill pad v room positive size independent
    parse limit (good.covered hh K e _ S _ limit room) uniformKey

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
