module

public import Proofs.BeeKEM.Security.CommonMassWeight
public import Proofs.BeeKEM.Security.CommonFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable (J : Design m q k L M) (p : Residual.Rule m) (hh : 0 < h)

def rawSet (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n)
    (r : Fin L) :=
  rawCells (probe J p r) hh e fill k (track A) pad

def flexSet (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q)
    (pad : Bits n) (r : Fin L) :=
  flexCells (probe J p r) hh enc fill k (tracked A) pad

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {J hh} {p : Residual.Rule m} {use : User m → Nat → Prop} (good : Strong J p use) {B : Nat} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (positive : 0 < M) (size : L = M * B)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads use A)

include good v room limit independent positive size reads

theorem raw_signed :
    let D := combine (rawSet J p hh e fill A pad)
    let R := Plain.supply S n m q h
    diff (coverage J p hh K e Data.unchanged S (fun _ ↦ A)) =
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  have eq := weighted (hh := hh) good fill pad (plain_matches e) v (fun _ ↦ limit) room
  have bind := Mass.queries limit
  have read := Mass.reads reads
  conv_rhs => rw [← zero_add (2 * _ * _ * _ * _)]
  refine divide positive size ?_
  rw [sub_zero, eq]
  exact AllowedTargets.signed (rawSet J p hh e fill A pad) R
    (fun r ↦ prob (probe J p r) hh (plain e) fill k (fun _ ↦ track A) pad S)
    independent (fun r ↦ aligned (probe J p r) hh e fill k (track A) pad)
    (fun r j b ↦ raw_step (probe J p r) hh e fill k (track A) pad j b v)
    (fun r ↦ Common.last (probe J p r) hh (plain e) fill k (fun _ ↦ track A) pad
      (good.includes r) (fun _ ↦ read) S (fun _ ↦ bind))

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads use (A t))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include good parse v room limit independent positive size reads uniformKey

theorem flex_signed :
    let D := combine (flexSet J p hh enc fill A pad)
    let R := Plain.supply S n m q h
    diff (coverage J p hh K e (Derived.transform enc decode) S A) =
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  have eq := weighted (hh := hh) good fill pad (derived_matches enc parse) v limit room
  conv_rhs => rw [← zero_add (2 * _ * _ * _ * _)]
  refine divide positive size ?_
  rw [sub_zero, eq]
  exact AllowedTargets.derived_signed (flexSet J p hh enc fill A pad) R
    (fun r ↦ prob (probe J p r) hh (derived enc) fill k (tracked A) pad S)
    independent (fun r j b ↦ flex_step (probe J p r) hh enc fill k (tracked A) pad j b v uniformKey)
    (fun r ↦ Common.last (probe J p r) hh (derived enc) fill k (tracked A) pad
      (good.includes r) (fun t ↦ Mass.reads (reads t)) S (fun t ↦ queries (limit t)))

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass
