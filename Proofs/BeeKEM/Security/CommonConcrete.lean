module

public import Proofs.BeeKEM.Security.CommonFinite
public import Proofs.BeeKEM.Security.ConcreteGame
public import Proofs.BeeKEM.Security.ConcreteTests
public import Proofs.BeeKEM.Security.ResidualSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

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

variable {J : Design m q k L M} {B : Nat} {use : User m → Nat → Prop}
    (positive : 0 < M) (size : L = M * B) (good : Sound J use)

include v room independent fixed positive size good

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads use A)

include limit reads

theorem raw_guarantee :
    let D := combine (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k| +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε := by
  intro D R
  rw [Raw.oneBound_eq D R v.pair]
  apply raw_result v fixed room.le limit
  exact raw_bound good fill pad v room positive size independent limit reads

theorem raw_of_zero
    (zero : Residual.missed (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k false = 0) :
    let D := combine (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε := by
  have no : Residual.gap (q := q) J.ok hh K e Data.unchanged S (fun _ ↦ A) k = 0 :=
    Residual.diff_zero _ _ _ _ _ _ zero
  have result := raw_guarantee (hh := hh) (e := e) fill pad v room independent fixed positive size good
    limit reads
  simpa only [no, abs_zero, zero_add] using result

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (reads : ∀ t, Public.Reads use (A t))

include parse limit uniformKey reads

theorem flex_guarantee :
    let D := combine (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|Residual.gap J.ok hh K e (Derived.transform enc decode) S A k| +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε := by
  intro D R
  rw [Flex.oneBound_eq D R v.pair]
  apply flex_result v fixed room.le limit
  exact flex_bound good fill pad v room positive size independent parse limit reads uniformKey

theorem flex_of_zero
    (zero : Residual.missed (q := q) J.ok hh K e (Derived.transform enc decode) S A k false = 0) :
    let D := combine (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε := by
  have no : Residual.gap (q := q) J.ok hh K e (Derived.transform enc decode) S A k = 0 :=
    Residual.diff_zero _ _ _ _ _ _ zero
  have result := flex_guarantee (hh := hh) fill pad v room independent fixed positive size good
    parse limit uniformKey reads
  simpa only [no, abs_zero, zero_add] using result

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
