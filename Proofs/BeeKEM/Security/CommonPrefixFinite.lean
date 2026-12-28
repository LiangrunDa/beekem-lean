module

public import Proofs.BeeKEM.Security.CommonPrefixCheck
public import Proofs.BeeKEM.Security.CommonAdaptiveFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable [Countable X]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {C : X → Menu m q L} {use : Access m} {hh : 0 < h}
    {K : Keys P} {S : Sources P Unit} {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw_main {A : Player P n m} {mark : User m → Bool} {F : Opening P n m X}
    (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads (fun a c ↦ use a c = true) A)
    (good : Replays C use k (fun _ ↦ mark) (fun _ ↦ F) (generate m q h hh K e)
      Data.unchanged (fun _ ↦ A) S) :
    let J := plan C use k
    let T := (decideTree (q := q) mark hh fill (plain e) k F).remember
    let D := combine (rawSet (extend J) (original J T) hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε :=
  Adaptive.raw_full fill pad v room (by decide) (one_mul L).symm independent fixed limit
    (supports C use k (fun _ ↦ mark) (fun _ ↦ F) (fun _ ↦ A) hh fill (plain e) S (fun _ ↦ reads))
    (covers C use k _ _ Data.unchanged _ hh fill _ S (plain_matches e) v good)

theorem flex_main {A : Derived.Tagged P n m q} {mark : Starts P m q}
    {F : Openings P n m q X} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads (fun a c ↦ use a c = true) (A t))
    (good : Replays C use k mark F (generate m q h hh K e) (Derived.transform enc decode) A S) :
    let J := plan C use k
    let T := decision k mark F hh fill (derived enc)
    let D := combine (flexSet (extend J) (exported J T) hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε :=
  Adaptive.flex_full fill pad v room (by decide) (one_mul L).symm independent fixed
    parse uniformKey limit (supports C use k mark F A hh fill (derived enc) S reads)
    (covers C use k mark F _ A hh fill _ S (derived_matches enc parse) v good)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
