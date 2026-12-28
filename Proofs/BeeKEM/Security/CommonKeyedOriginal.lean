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

variable (D : Policy P m q h B) {A : Player P n m}
    (limit : Game.QueryBound A (q+1)) (reads : Public.Reads (fun u c ↦ D.use u c = true) A)

include limit reads

local notation "J" => plainDesign D k
local notation "U" => fun _ : Slot q → P.PK ↦ D

theorem raw_signed :
    diff (Plain.rate (q := q) hh K e S A k) =
      Route.gap publicTable J S (fun _ ↦ A) hh K e Data.unchanged +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Phase.rawDelta T (D.original hh fill k pad e A false) := by
  have check := D.raw_audit k S reads
  have eq := Route.weighted (hh := hh) fill pad (plain_matches e) check.reads v
    (fun _ ↦ limit) room (D.plain_uniform k)
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  refine Common.divide Nat.zero_lt_one (Nat.one_mul B).symm (eq.trans ?_)
  let R := locate U hh (plain e) fill k (fun _ ↦ A) pad e
  have ok := conforms U hh (plain e) fill k (fun _ ↦ A) pad e false
  exact Pack.raw_sum T
    (fun r ↦ Route.rate publicTable (Route.branch J r) hh (plain e) fill k (fun _ ↦ A) pad S)
    independent (Keyed.original mask (cells U k false) k R hh fill pad e A)
    (fun i j b ↦ Keyed.aligned _ _ _ _ _ _ _ j b ok i)
    (fun j b ↦ Keyed.raw_step mask k R hh fill pad v j b (Route.branch J) (fun _ _ ↦ rfl) ok)
    (fun r ↦ check.reads.last fill pad (fun _ ↦ limit) r)

theorem raw_probe :
    diff (Route.Census.hit publicTable J (Mass.any m) G Data.unchanged (fun _ ↦ A) S) =
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * Phase.rawDelta T (D.original hh fill k pad e A true) := by
  have check := D.raw_audit k S reads
  have eq := check.weighted (hh := hh) fill pad (fun _ ↦ limit) (plain_matches e) v room
    (D.plain_uniform k)
  rw [Nat.cast_one,one_mul] at eq
  let a := Mass.track A
  let C := Route.Census.observe J (Mass.any m)
  let R := locate U hh (plain e) fill k (fun _ ↦ a) pad e
  have ok := conforms U hh (plain e) fill k (fun _ ↦ a) pad e true
  refine eq.trans ?_
  exact Pack.raw_sum T
    (fun r ↦ Route.rate publicTable (C r) hh (plain e) fill k (fun _ ↦ a) pad S)
    independent (Keyed.original mask (cells U k true) k R hh fill pad e a)
    (fun i j b ↦ Keyed.aligned _ _ _ _ _ _ _ j b ok i)
    (fun j b ↦ Keyed.raw_step mask k R hh fill pad v j b C (fun _ _ ↦ rfl) ok)
    (fun r ↦ check.last fill pad (fun _ ↦ limit) r)

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
