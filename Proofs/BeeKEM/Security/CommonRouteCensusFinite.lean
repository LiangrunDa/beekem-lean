module

public import Proofs.BeeKEM.Security.CommonRouteCensusWeight
public import Proofs.BeeKEM.Security.CommonRouteFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Mass (tracked track)

open AllowedTargets

variable (J : X → Design m q k L M) (p : Residual.Rule m)

def rawSet (pick : Fin L → RawPick P m q h X) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n) (r : Fin L) :=
  rawCells (observe J p r) (pick r) hh e fill k (track A) pad

def flexSet (pick : Fin L → FlexPick P m q h X) (hh : 0 < h)
    (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) (r : Fin L) :=
  flexCells (observe J p r) (pick r) hh enc fill k (tracked A) pad

variable [Countable X]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {R : Branch P m q h X} {J p} {hh : 0 < h} {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (stable : Uniform R J)

include v room positive size independent stable

section Original

variable {A : Player P n m} {pick : Fin L → RawPick P m q h X}
    (limit : Game.QueryBound A (q+1)) (audit : Audit R J p S (fun _ ↦ A))
    (choose : ∀ r, RawMatch R (branch J r) K (pick r))

include limit audit choose

theorem original :
    let D := combine (rawSet J p pick hh e fill A pad)
    let S' := Plain.supply S n m q h
    diff (hit R J p (generate m q h hh K e) Data.unchanged (fun _ ↦ A) S) =
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D S') + diff (Raw.testE D S') + diff (Raw.testOut D S')) := by
  intro D S'
  have eq := audit.weighted (hh := hh) fill pad (fun _ ↦ limit) (plain_matches e) v room stable
  refine sub_eq_iff_eq_add'.mpr (divide positive size (eq.trans ?_))
  exact raw_signed (rawSet J p pick hh e fill A pad) S'
    (fun r ↦ rate R (observe J p r) hh (plain e) fill k (fun _ ↦ track A) pad S) independent
    (fun r ↦ aligned (observe J p r) (pick r) hh e fill k (track A) pad)
    (fun r j b ↦ raw_step R (observe J p r) hh fill k pad j b (pick r) e (track A) v (choose r))
    (fun r ↦ audit.last fill pad (fun _ ↦ limit) r)

end Original

section DerivedOutput

variable {A : Derived.Tagged P n m q} {pick : Fin L → FlexPick P m q h X}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (audit : Audit R J p S A)
    (choose : ∀ r, FlexMatch R (branch J r) K (pick r))

include parse uniformKey limit audit choose

theorem exported :
    let D := combine (flexSet J p pick hh enc fill A pad)
    let S' := Plain.supply S n m q h
    diff (hit R J p (generate m q h hh K e) (Derived.transform enc decode) A S) =
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D S') + diff (Flex.testE D S')) := by
  intro D S'
  have eq := audit.weighted (hh := hh) fill pad limit (derived_matches enc parse) v room stable
  refine sub_eq_iff_eq_add'.mpr (divide positive size (eq.trans ?_))
  exact flex_signed (flexSet J p pick hh enc fill A pad) S'
    (fun r ↦ rate R (observe J p r) hh (derived enc) fill k (tracked A) pad S) independent
    (fun r j b ↦ flex_step R (observe J p r) hh fill k pad j b (pick r) enc (tracked A) v uniformKey (choose r))
    (fun r ↦ audit.last fill pad limit r)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census
