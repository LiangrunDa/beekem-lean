module

public import Proofs.BeeKEM.Security.SelectLevelsInstantBudgets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Immediate

open Forecast (expanded longer)

open Forecast (Bounded)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} (b : Bounded m) (pb : PolyBound bits)
    (small : Negligible S.honestError)
include b pb

theorem flex_bounded :
    (∀ q : Nat → Nat, PolyBound q → Forecast.FlexOne S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexCheck S m q := by
  constructor
  · intro all q pq σ T fast _
    exact all q pq T fast
  intro one q pq
  exact Forecast.flex_one b.poly pq pb (flex_full b.poly pq (Family.enough q)
    (one _ (Forecast.poly b.poly pq)) (b.tables pq))

theorem flex_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexCheck S m q :=
  (Forecast.flex_ki b pb).trans (flex_bounded b pb)

include small in
theorem flex_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexCheck S m q :=
  (Forecast.flex_equiv b pb small).trans (flex_bounded b pb)

theorem raw_bounded :
    (∀ q : Nat → Nat, PolyBound q → Forecast.RawOne S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawCheck S m q := by
  constructor
  · intro all q pq σ T fast _
    exact all q pq T fast
  intro one q pq
  exact Forecast.raw_one b.poly pq pb (raw_full b.poly pq (Family.enough q)
    (one _ (Forecast.poly b.poly pq)) (b.tables pq))

theorem raw_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → RawCheck S m q :=
  (Forecast.raw_ki b pb).trans (raw_bounded b pb)

include small in
theorem raw_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawCheck S m q :=
  (Forecast.raw_equiv b pb small).trans (raw_bounded b pb)

end Immediate

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
