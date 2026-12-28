module

public import Proofs.BeeKEM.Security.CommonKeyedRoute
public import Proofs.BeeKEM.Security.PhaseCollect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

namespace Policy

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (k : Nat) {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

local notation "T" => Plain.supply S n m q h
local notation "G" => generate m q h hh K e

include v room independent

variable (F : Family P m q h B) {A : Derived.Tagged P n m q}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (reads : Reads F A)

include parse uniformKey limit reads

local notation "J" => tagDesign F k

theorem flex_signed :
    diff (Derived.rate hh K e enc decode S A k) =
      Route.gap publicData J S A hh K e (Derived.transform enc decode) +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Phase.flexDelta T (exported F hh fill k pad e enc A false) := by
  have check := flex_audit F k S reads
  have eq := Route.weighted (hh := hh) fill pad (derived_matches enc parse) check.reads v
    limit room (tag_uniform F k)
  refine Common.divide Nat.zero_lt_one (Nat.one_mul B).symm (eq.trans ?_)
  let R := locate F hh (derived enc) fill k A pad e
  have ok := conforms F hh (derived enc) fill k A pad e false
  exact Pack.flex_sum T
    (fun r ↦ Route.rate publicData (Route.branch J r) hh (derived enc) fill k A pad S)
    independent (Keyed.exported mask (cells F k false) k R hh fill pad enc A)
    (fun j b ↦ Keyed.flex_step mask k R hh fill pad v j b (cells F k false)
      (cells_mask F k false) uniformKey ok)
    (fun r ↦ check.reads.last fill pad limit r)

theorem flex_probe :
    diff (Route.Census.hit publicData J (Mass.any m) G (Derived.transform enc decode) A S) =
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Phase.flexDelta T (exported F hh fill k pad e enc A true) := by
  have check := flex_audit F k S reads
  have eq := check.weighted (hh := hh) fill pad limit (derived_matches enc parse) v room
    (tag_uniform F k)
  rw [Nat.cast_one,one_mul] at eq
  let a := Mass.tracked A
  let C := Route.Census.observe J (Mass.any m)
  let R := locate F hh (derived enc) fill k a pad e
  have ok := conforms F hh (derived enc) fill k a pad e true
  refine eq.trans ?_
  exact Pack.flex_sum T
    (fun r ↦ Route.rate publicData (C r) hh (derived enc) fill k a pad S)
    independent (Keyed.exported mask (cells F k true) k R hh fill pad enc a)
    (fun j b ↦ Keyed.flex_step mask k R hh fill pad v j b (cells F k true)
      (cells_mask F k true) uniformKey ok)
    (fun r ↦ check.last fill pad limit r)

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
