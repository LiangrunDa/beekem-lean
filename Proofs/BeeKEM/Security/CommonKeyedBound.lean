module

public import Proofs.BeeKEM.Security.CommonPackProfileBound
public import Proofs.BeeKEM.Security.CommonKeyedOriginal
public import Proofs.BeeKEM.Security.CommonKeyedDerived

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

namespace Policy

open Phase (Bounds rawDelta flexDelta)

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

section Raw

variable (D : Policy P m q h B) {A : Player P n m}
    (limit : Game.QueryBound A (q+1)) (reads : Public.Reads (fun u c ↦ D.use u c = true) A)

include limit reads

theorem raw_bounds :
    let c := fun b ↦ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
      rawDelta T (D.original hh fill k pad e A b)
    let V := profile (fun _ ↦ D)
    Bounds (diff (Plain.rate (q := q) hh K e S A k)) (c false) (c true)
      (Profile.error V k G Data.unchanged (fun _ ↦ A) S)
      (Profile.missed V k G Data.unchanged (fun _ ↦ A) S) :=
  Profile.audit (profile (fun _ ↦ D)) Data.unchanged (fun _ ↦ A) S publicTable (D.plainDesign k)
    (fun x t ↦ (D.ok (table x) k t).symm)
    (raw_signed k fill pad v room independent D limit reads)
    (raw_probe k fill pad v room independent D limit reads)

end Raw

variable (F : Family P m q h B) {A : Derived.Tagged P n m q}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (reads : Reads F A)

include parse uniformKey limit reads

theorem flex_bounds :
    let c := fun b ↦ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
      flexDelta T (exported F hh fill k pad e enc A b)
    let V := profile F
    Bounds (diff (Derived.rate hh K e enc decode S A k)) (c false) (c true)
      (Profile.error V k G (Derived.transform enc decode) A S)
      (Profile.missed V k G (Derived.transform enc decode) A S) :=
  Profile.audit (profile F) (Derived.transform enc decode) A S publicData (tagDesign F k)
    (fun x t ↦ ((F (Derived.tags x)).ok (table x) k t).symm)
    (flex_signed k fill pad v room independent F parse uniformKey limit reads)
    (flex_probe k fill pad v room independent F parse uniformKey limit reads)

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
