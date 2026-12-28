module

public import Proofs.BeeKEM.Security.CommonAdaptiveCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable {J : X → Design m q k L M}
variable [Countable X]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh : 0 < h} {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

variable {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room positive size independent fixed

section Original

variable {A : Player P n m} {U : Decision P m q h X}
    (limit : Game.QueryBound A (q+1))
    (ok : Supports J (fun _ ↦ U) S (fun _ ↦ A))

include limit ok

theorem raw_guarantee :
    let D := combine (rawSet (extend J) (original J U) hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (|gap (route J (fun _ ↦ U)) (extend J) S (fun _ ↦ A) hh K e Data.unchanged| +
        2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε :=
  Route.raw_guarantee fill pad v room positive size independent (stable J (fun _ ↦ U)) fixed
    limit (reads _ _ _ _ ok) (raw_match J K U)

theorem raw_full
    (yes : Covers J (fun _ ↦ U) S (fun _ ↦ A) (generate m q h hh K e) Data.unchanged) :
    let D := combine (rawSet (extend J) (original J U) hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε :=
  Route.raw_full fill pad v room positive size independent (stable J (fun _ ↦ U)) fixed
    limit (reads _ _ _ _ ok) (raw_match J K U)
    ((covers_iff _ _ _ _ _ _).mp yes)

end Original

section DerivedOutput

variable {A : Derived.Tagged P n m q} {T : Policy P m q h X}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (ok : Supports J T S A)

include parse uniformKey limit ok

theorem flex_guarantee :
    let D := combine (flexSet (extend J) (exported J T) hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (|gap (route J T) (extend J) S A hh K e (Derived.transform enc decode)| +
        2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε :=
  Route.flex_guarantee fill pad v room positive size independent (stable J T) fixed
    parse uniformKey limit (reads _ _ _ _ ok) (flex_match J T K)

theorem flex_full
    (yes : Covers J T S A (generate m q h hh K e) (Derived.transform enc decode)) :
    let D := combine (flexSet (extend J) (exported J T) hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε :=
  Route.flex_full fill pad v room positive size independent (stable J T) fixed
    parse uniformKey limit (reads _ _ _ _ ok) (flex_match J T K)
    ((covers_iff _ _ _ _ _ _).mp yes)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
