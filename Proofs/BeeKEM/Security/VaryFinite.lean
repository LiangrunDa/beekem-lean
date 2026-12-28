module

public import Proofs.BeeKEM.Security.VaryStart
public import Proofs.BeeKEM.Security.VaryEnd
public import Proofs.BeeKEM.Security.FlexBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    {A : Derived.Tagged P n m q} {k : Nat}
    (parse : Function.LeftInverse decode e) (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (queries : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (never : ∀ t, NeverCompromise (A t))
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse v queries room never independent uniformKey

theorem signed :
    let D := programs hh fill k A enc pad
    let R := supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      2 * ((q+1 : Nat) : ℝ) * h * (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  rw [funext (start parse fill queries room never v hh k enc pad)]
  exact Flex.signed D R (prob hh fill k A enc pad S) independent
    (row_step hh fill k A enc pad v) (last hh fill k A enc pad S uniformKey queries)

theorem bound :
    let D := programs hh fill k A enc pad
    let R := supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      2 * ((q+1 : Nat) : ℝ) * h * (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, funext (start parse fill queries room never v hh k enc pad)]
  exact Flex.bound D R (prob hh fill k A enc pad S) independent
    (row_step hh fill k A enc pad v) (last hh fill k A enc pad S uniformKey queries)

end Proofs.BeeKEM.Security.Live.Wide.Varying
