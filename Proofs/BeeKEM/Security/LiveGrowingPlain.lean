module

public import Proofs.BeeKEM.Security.LiveGrowingFamily
public import Proofs.BeeKEM.Security.PlainFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.All

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m h : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (r : Nat) (guess : Live.Wave.Round.Judge (People m) P n)
    (k : Nat)

theorem plain_scope (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit) :
    Wide.Plain.Scope (q := cost m r) hh K e S (strategy m r guess) k :=
  ae_of_all _ (ready m r hh K e Data.unchanged guess k)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {K : Keys P} {S : Sources P Unit} (e : P.SK ↪ Bits n) (fill : P.SK) (pad : Bits n)

abbrev layers (m r : Nat) := Nat.clog 2 (cost m r + 2) + 1
abbrev layers_pos (m r : Nat) : 0 < layers m r := Nat.succ_pos _

theorem plain_bound (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs) :
    let q := cost m r
    let h := layers m r
    let A := strategy m r guess
    let D := Raw.twin (Wide.Plain.programs (q := q) (layers_pos m r) e fill k A pad)
    let R := Wide.Plain.supply S n (m+1) q h
    (Wide.generate (m+1) q h (layers_pos m r) K e).controller.source.game.ki
        (law (Wide.draws S (m+1) q h) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) :=
  Wide.Plain.bound fill pad v (bound m r guess) (Nat.lt_succ_self _)
    (plain_scope r guess k (layers_pos m r) K e S) independent

end Proofs.BeeKEM.Security.Live.Growing.All
