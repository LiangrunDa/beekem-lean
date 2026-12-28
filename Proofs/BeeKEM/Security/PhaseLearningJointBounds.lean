module

public import Proofs.BeeKEM.Security.PhaseLearningJointGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack Pack.Keyed Pack.Keyed.Policy
variable {P : Suite} {n m q h k L M B : Nat}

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

variable (D : Pack.Keyed.Policy P m q h B) {A : Wide.Player P n m}
    (limit : Game.QueryBound A (q+1)) (reads : Public.Reads (fun u c ↦ D.use u c = true) A)

include limit reads

theorem raw_bounds :
    let c := fun b ↦ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
      rawDelta T (D.original hh fill k pad e A b)
    let V := Policy.profile (fun _ ↦ D)
    Bounds (diff (Plain.rate (q := q) hh K e S A k)) (c false) (c true)
      (risk k G Data.unchanged (fun _ ↦ A) S V)
      (Profile.missed V k G Data.unchanged (fun _ ↦ A) S) :=
  bounds Data.unchanged (fun _ ↦ A) S (Policy.profile (fun _ ↦ D)) publicTable (D.plainDesign k)
    (fun x t ↦ (D.ok (table x) k t).symm)
    (D.raw_bounds k fill pad v room independent limit reads)
    (raw_signed k fill pad v room independent D limit reads)

end Raw

variable (F : Policy.Family P m q h B) {A : Derived.Tagged P n m q}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (reads : Policy.Reads F A)

include parse uniformKey limit reads

theorem flex_bounds :
    let c := fun b ↦ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
      flexDelta T (Policy.exported F hh fill k pad e enc A b)
    let V := Policy.profile F
    Bounds (diff (Derived.rate hh K e enc decode S A k)) (c false) (c true)
      (risk k G (Derived.transform enc decode) A S V)
      (Profile.missed V k G (Derived.transform enc decode) A S) :=
  bounds (Derived.transform enc decode) A S (Policy.profile F) publicData (tagDesign F k)
    (fun x t ↦ ((F (Derived.tags x)).ok (table x) k t).symm)
    (Policy.flex_bounds k fill pad v room independent F parse uniformKey limit reads)
    (flex_signed k fill pad v room independent F parse uniformKey limit reads)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
