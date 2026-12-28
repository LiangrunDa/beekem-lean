module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

open Reserve (big le_big)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable {H : Nat} (p : Instant.Rule (User m)) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) ≤ h) (hH : 0 < H) (upper : Nat.clog 2 (q+2) ≤ H)

include independent room upper

theorem flex_lift (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (T : Tagged P m n q σ) :
    flex p S hh K e enc decode (select T) =
      Derived.rate hH K e enc decode S (Actor.select (tagged p T)) 1 := by
  let B := fun ids ↦ replay p (select T ids)
  have lim : ∀ ids, Advance.Limit (B ids) (q+1) :=
    fun ids ↦ limit p _ ((T ids).value.queryBound (q+1))
  have step := Height.ByRows.flex_rate hh K e S independent 1 B lim room hH upper enc decode
  have enlarge := Padding.ByRows.flex_rate (le_big m q) hH K e S 1 B lim upper enc decode
  rw [flex_replay,show Actor.select (tagged p T) = _ from funext (tagged_code p T)]
  exact step.trans enlarge

theorem raw_lift (C : Code P m n σ) :
    raw p S hh K e q (C.player (q+1)) =
      Plain.rate (q := big m q) hH K e S ((outer p q C).player (big m q+1)) 1 := by
  let B := replay p (C.player (q+1))
  have lim : Advance.Limit B (q+1) := limit p _ (C.queryBound _)
  have step := Height.ByRows.raw_rate hh K e S independent 1 room hH upper B lim
  have enlarge := Padding.ByRows.raw_rate (le_big m q) hH K e S 1 upper B lim
  rw [raw_replay,outer_code]
  exact step.trans enlarge

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
