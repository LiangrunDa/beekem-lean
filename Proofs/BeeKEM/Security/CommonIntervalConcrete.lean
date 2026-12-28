module

public import Proofs.BeeKEM.Security.CommonIntervalRun
public import Proofs.BeeKEM.Security.CommonConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

open MeasureTheory IdealSecret SingleChallenge Batch.Path AllowedTargets
open scoped ENNReal

variable {P : Suite} {n m q h k : Nat} {use : Access m}

theorem reads_all (A : Player P n m) : Public.Reads (fun a c ↦ all m a c = true) A := by
  simpa only [all, eq_self] using Public.Reads.all A

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {hh : 0 < h} {K : Keys P} {S : Sources P Unit} {e : P.SK ↪ Bits n}
    (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads (fun a c ↦ use a c = true) A)
    (ok : Covered (q := q) hh K e Data.unchanged S (fun _ ↦ A) k use) :
    let J := (menu m q).design k use
    let D := combine (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * (width m q : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε :=
  raw_of_zero (B := width m q) fill pad v room independent fixed
    (Nat.succ_pos _) (Nat.one_mul _).symm ((menu m q).sound k use) limit reads ok.missed

theorem flex {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (reads : ∀ t, Public.Reads (fun a c ↦ use a c = true) (A t))
    (ok : Covered hh K e (Derived.transform enc decode) S A k use) :
    let J := (menu m q).design k use
    let D := combine (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (width m q : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε :=
  flex_of_zero (B := width m q) fill pad v room independent fixed
    (Nat.succ_pos _) (Nat.one_mul _).symm ((menu m q).sound k use)
    parse limit uniformKey reads ok.missed

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
