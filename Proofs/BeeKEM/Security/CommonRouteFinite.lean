module

public import Proofs.BeeKEM.Security.CommonRouteRate
public import Proofs.BeeKEM.Security.CommonRouteHeader
public import Proofs.BeeKEM.Security.CommonRouteSigned
public import Proofs.BeeKEM.Security.CommonConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable (J : X → Design m q k L M)

def rawSet (pick : Fin L → RawPick P m q h X) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n) (r : Fin L) :=
  rawCells (branch J r) (pick r) hh e fill k A pad

def flexSet (pick : Fin L → FlexPick P m q h X) (hh : 0 < h)
    (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) (r : Fin L) :=
  flexCells (branch J r) (pick r) hh enc fill k A pad

variable [Countable X]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {R : Branch P m q h X} {J} {hh : 0 < h} {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (stable : Uniform R J)

include v room positive size independent stable

section Original

variable {A : Player P n m} {pick : Fin L → RawPick P m q h X}
    (limit : Game.QueryBound A (q+1)) (reads : Reads R J S (fun _ ↦ A))
    (choose : ∀ r, RawMatch R (branch J r) K (pick r))

include limit reads choose

theorem original :
    let D := combine (rawSet J pick hh e fill A pad)
    let S' := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      gap R J S (fun _ ↦ A) hh K e Data.unchanged +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D S') + diff (Raw.testE D S') + diff (Raw.testOut D S')) := by
  intro D S'
  have eq := weighted (hh := hh) fill pad (plain_matches e) reads v (fun _ ↦ limit) room stable
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  refine divide positive size (eq.trans ?_)
  exact raw_signed (rawSet J pick hh e fill A pad) S'
    (fun r ↦ rate R (branch J r) hh (plain e) fill k (fun _ ↦ A) pad S) independent
    (fun r ↦ aligned (branch J r) (pick r) hh e fill k A pad)
    (fun r j b ↦ raw_step R (branch J r) hh fill k pad j b (pick r) e A v (choose r))
    (fun r ↦ reads.last fill pad (fun _ ↦ limit) r)

end Original

section DerivedOutput

variable {A : Derived.Tagged P n m q} {pick : Fin L → FlexPick P m q h X}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (reads : Reads R J S A)
    (choose : ∀ r, FlexMatch R (branch J r) K (pick r))

include parse uniformKey limit reads choose

theorem exported :
    let D := combine (flexSet J pick hh enc fill A pad)
    let S' := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      gap R J S A hh K e (Derived.transform enc decode) +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D S') + diff (Flex.testE D S')) := by
  intro D S'
  have eq := weighted (hh := hh) fill pad (derived_matches enc parse) reads v limit room stable
  refine divide positive size (eq.trans ?_)
  exact flex_signed (flexSet J pick hh enc fill A pad) S'
    (fun r ↦ rate R (branch J r) hh (derived enc) fill k A pad S) independent
    (fun r j b ↦ flex_step R (branch J r) hh fill k pad j b (pick r) enc A v uniformKey (choose r))
    (fun r ↦ reads.last fill pad limit r)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
