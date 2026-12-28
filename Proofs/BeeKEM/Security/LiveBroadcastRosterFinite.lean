module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Common.Route (Tags)
open MeasureTheory Proofs.BeeKEM.Security.Batch.Path AllowedTargets
open Common.Route (rawSet flexSet fromInitial fromHeader)
open scoped ENNReal

variable {m n q h : Nat} {a : User m}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} {S : Sources P Unit}
    (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw_bound {A : Player P n m} {pick : Choice P m} (same : ∀ pk, (pick pk).founder = a)
    (plan : Policy pick A) (queries : Game.QueryBound A (q+1)) (k : Nat) :
    let D := combine (rawSet (Window.design q k)
      (fun _ ↦ fromInitial (mark a) pick) hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε := by
  simpa only [Nat.cast_one, mul_one] using! Common.Route.raw_full (B := 1) fill pad v room
    Nat.zero_lt_one rfl independent (fun _ ↦ Common.Route.initial_stable _ _) fixed queries
    (reads k S _ _) (raw_match k K a pick same) (raw_full k S hh K e plan queries)

theorem flex_bound {A : Derived.Tagged P n m q} {pick : Named P m q}
    {captain : Tags P q → User m} (same : ∀ t p, (pick t p).founder = captain t)
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (plan : ∀ ids, Policy (pick ids) (A ids))
    (queries : ∀ ids, Game.QueryBound (A ids) (q+1)) (k : Nat) :
    let D := combine (flexSet (Window.design q k)
      (fun _ ↦ fromHeader (fun t ↦ mark (captain t)) pick) hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε := by
  simpa only [Nat.cast_one, mul_one] using! Common.Route.flex_full (B := 1) fill pad v room
    Nat.zero_lt_one rfl independent (fun _ ↦ Common.Route.header_stable _ _) fixed parse uniformKey
    queries (reads k S _ _) (flex_match k K captain pick same)
    (flex_full k S (Derived.transform enc decode) hh K e plan queries)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
