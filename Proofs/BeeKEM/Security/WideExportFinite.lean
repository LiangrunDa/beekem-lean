module

public import Proofs.BeeKEM.Security.WideExportTerminal
public import Proofs.BeeKEM.Security.WideExportStart
public import Proofs.BeeKEM.Security.ExportUnifiedFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {K : Keys P} {e : P.SK ↪ Bits n} {hh : 0 < h} {A : Tagged P n m q} {k : Nat}
    {enc : P.DK → Bits n} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e) (fill : P.SK)
    (queries : ∀ t, Game.QueryBound (A t) (q+1))
variable {S : Sources P Unit} (v : Two.Consistent S K)
    (height : ∀ᵐ x ∂draws S m q h, Height hh K e (A (tags x)) k x)
variable (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse queries v height independent uniformKey

theorem signed :
    let D := rowTest hh e fill k A enc decode
    let F := rootTest hh e fill k A enc
    let R := source S n m q h
    diff (rate hh K e enc decode S A k) =
      2 * ((q+1 : Nat) : ℝ) * h * (diff (Linear.testH D R) + diff (Linear.testE D R)) +
      ((q+1 : Nat) : ℝ) * diff (Export.testOut F R enc) := by
  intro D F R
  rw [funext (rate_start parse fill queries v height enc)]
  exact Export.signed D F R enc (prob hh e fill k A enc S) independent uniformKey
    (row_step hh e fill k A enc parse v) (terminal_sum hh e fill k A enc v queries)

theorem linear_bound :
    let D := rowTest hh e fill k A enc decode
    let F := rootTest hh e fill k A enc
    let R := source S n m q h
    ki hh K e enc decode S A k ≤
      2 * ((q+1 : Nat) : ℝ) * h * (|diff (Linear.testH D R)| + |diff (Linear.testE D R)|) +
      ((q+1 : Nat) : ℝ) * |diff (Export.testOut F R enc)| := by
  intro D F R
  rw [start parse fill queries v height]
  exact Export.bound D F R enc (prob hh e fill k A enc S) independent uniformKey
    (row_step hh e fill k A enc parse v) (terminal_sum hh e fill k A enc v queries)

end Proofs.BeeKEM.Security.Live.Wide.Derived
