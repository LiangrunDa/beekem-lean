module

public import Proofs.BeeKEM.Security.LaterStart
public import Proofs.BeeKEM.Security.FlexTwin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Varying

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
    (room : Nat.clog 2 (q+2) < h)
    (scope : Scope hh K e enc decode S A k)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse v queries room independent uniformKey

include scope in
theorem signed :
    let D := Flex.twin (programs hh fill k A enc pad)
    let R := supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      2 * ((q+1 : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  rw [start fill pad parse v queries room scope]
  exact Flex.twin_signed (programs hh fill k A enc pad) R
    (fun i ↦ prob hh fill k A enc pad i S) independent
    (fun i ↦ row_step hh fill k A enc pad i v)
    (fun i ↦ last hh fill k A enc pad i S uniformKey queries)

include scope in
theorem bound :
    let D := Flex.twin (programs hh fill k A enc pad)
    let R := supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      2 * ((q+1 : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, start fill pad parse v queries room scope]
  exact Flex.twin_bound (programs hh fill k A enc pad) R
    (fun i ↦ prob hh fill k A enc pad i S) independent
    (fun i ↦ row_step hh fill k A enc pad i v)
    (fun i ↦ last hh fill k A enc pad i S uniformKey queries)

theorem policy_bound (policy : ∀ t, Archive.Policy (A t)) :
    let D := Flex.twin (programs hh fill k A enc pad)
    let R := supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      2 * ((q+1 : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) :=
  bound parse fill pad v queries room (scope_of_policy hh K e enc decode S k queries policy)
    independent uniformKey

end Proofs.BeeKEM.Security.Live.Wide.Later
