module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealChecked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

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

open Common.Route.Adaptive.Prefix
open Common.Route.Adaptive (extend exported)

theorem raw_bound (B : Plan P n a) (ok : B.Fits q) (k : Nat) :
    let J := plan (catalogue (P := P) m n q) (Common.all m) k
    let T := (decideTree (q := q) (Span.others a) hh fill (Wide.Select.plain e) k
      (Auto.opening (Span.others a) B.observe B.player)).remember
    let D := combine (rawSet (extend J) (Common.Route.Adaptive.original J T) hh e fill B.player pad)
    let S' := Plain.supply S (n+1) m q h
    OriginalResult q hh K e S B.player k
      (2 * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε := by
  let G := generate m q h hh K e
  have eq : Auto.error (catalogue m n q) k (fun _ ↦ Span.others a) (fun _ ↦ B.observe)
      G Data.unchanged (fun _ ↦ B.player) S = 0 :=
    Design.zero (fun _ ↦ ⟨a,B⟩) G Data.unchanged k (fun _ ↦ ok) S
  unfold G at eq
  simpa only [eq, zero_add, Nat.cast_one, mul_one] using!
    Auto.raw_bound (hh := hh) (e := e) (catalogue m n q) k fill pad v room independent fixed
      (Span.others a) B.observe (B.limit_player ok)

theorem flex_bound (C : Tags P q → Design P n m) (ok : Design.Fits C)
    {decode : Bits (n+1) → P.SK} {enc : P.DK → Bits (n+1)}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform (n+1))) (k : Nat) :
    let J := plan (catalogue (P := P) m n q) (Common.all m) k
    let T := Auto.trees k (Design.start C) (Design.observers C) (Design.play C) hh fill
      (Wide.Select.derived enc)
    let D := combine (flexSet (extend J) (exported J T) hh enc fill (Design.play C) pad)
    let S' := Plain.supply S (n+1) m q h
    DerivedResult hh K e enc decode S (Design.play C) k
      (2 * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε := by
  have eq := Design.zero C (generate m q h hh K e) (Derived.transform enc decode) k ok S
  simpa only [eq, zero_add, Nat.cast_one, mul_one] using!
    Auto.flex_bound (hh := hh) (catalogue m n q) k fill pad v room independent fixed
      (Design.start C) (Design.observers C) parse uniformKey (Design.queries C ok)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
