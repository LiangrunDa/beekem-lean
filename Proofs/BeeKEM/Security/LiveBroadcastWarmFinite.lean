module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path AllowedTargets
open Common.Route (rawSet flexSet Tags)
open scoped ENNReal

variable {m n q h : Nat} {a : User m}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits (n+1)} {S : Sources P Unit}
    (fill : P.SK) (pad : Bits (n+1)) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw_bound (b : Opening P m) (fit : b.Fits q) (k : Nat) :
    let D := combine (rawSet (Window.design q k)
      (fun _ ↦ Common.Route.Adaptive.choose (b.route hh k)) hh e fill (b.act n) pad)
    let S' := Plain.supply S (n+1) m q h
    OriginalResult q hh K e S (b.act n) k
      (2 * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε := by
  simpa only [Nat.cast_one, mul_one] using! Common.Route.raw_full (B := 1) fill pad v room
    Nat.zero_lt_one rfl independent (fun s ↦ (b.local_choice hh k fit s).stable)
    fixed (b.limit fit n) (Roster.reads k S _ _)
    (fun s ↦ (b.local_choice hh k fit s).raw K) (raw_full hh K e k v b fit)

theorem flex_bound (openings : Tags P q → Opening P m) (fit : ∀ ids, (openings ids).Fits q)
    {decode : Bits (n+1) → P.SK} {enc : P.DK → Bits (n+1)}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform (n+1))) (k : Nat) :
    let A := fun ids ↦ (openings ids).act n
    let D := combine (flexSet (Window.design q k)
      (fun _ ↦ Common.Route.Adaptive.dispatch (fun ids ↦ (openings ids).route hh k))
      hh enc fill A pad)
    let S' := Plain.supply S (n+1) m q h
    DerivedResult hh K e enc decode S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε := by
  have localOk (s : Fin 1) (ids) := (openings ids).local_choice hh k (fit ids) s
  simpa only [Nat.cast_one, mul_one] using! Common.Route.flex_full (B := 1) fill pad v room
    Nat.zero_lt_one rfl independent (fun s ↦ Common.Route.Adaptive.tags_stable (localOk s))
    fixed parse uniformKey (fun ids ↦ (openings ids).limit (fit ids) n) (Roster.reads k S _ _)
    (fun s ↦ Common.Route.Adaptive.tags_match (localOk s) K)
    (flex_full hh K e (Derived.transform enc decode) k v openings fit)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
