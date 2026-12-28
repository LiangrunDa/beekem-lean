module

public import Proofs.BeeKEM.Security.SelectLevelsReserveMenus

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

namespace Forecast

open Lottery.Retry (mean)

def Bounded (m : Nat → Nat) := ∃ M t, ∀ z ≥ t, m z ≤ M

theorem Bounded.poly (b : Bounded m) : PolyBound m := by
  obtain ⟨M,t,le⟩ := b
  exact ⟨1,max M t,fun z h ↦ by simpa using (le z (max_le_iff.mp h).2).trans (max_le_iff.mp h).1⟩

theorem Bounded.tables (b : Bounded m) (pq : PolyBound q) :
    PolyBound (fun z ↦ (q z+2)^(m z+1)) := by
  obtain ⟨M,t,le⟩ := b
  obtain ⟨c,u,big⟩ := Phase.Learning.BatchFit.Many.Meter.pow_poly (pq.add (PolyBound.const 2)) (M+1)
  refine ⟨c,max t u,fun z h ↦ ?_⟩
  exact (Nat.pow_le_pow_right (by omega : 0 < q z + 2)
    (Nat.succ_le_succ (le z (max_le_iff.mp h).1))).trans (big z (max_le_iff.mp h).2)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} (b : Bounded m) (pb : PolyBound bits)
    (small : Negligible S.honestError)
include b pb

theorem flex_budgets :
    (∀ q : Nat → Nat, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexOne S m q := by
  refine ⟨fun all q pq ↦ flex_one b.poly pq pb (all q pq),fun one q pq ↦ ?_⟩
  exact flex_full b.poly pq (Family.enough q) (one _ (poly b.poly pq)) (b.tables pq)

theorem flex_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexOne S m q := by
  constructor
  · intro all
    exact (flex_budgets b pb).mp fun q pq ↦ (Target.flex_ki_iff b.poly pb pq).mp
      (all q pq (Varying.positive q) (Family.enough q))
  intro one q pq h hh room r pr
  exact (flex_full b.poly pq room (one _ (poly b.poly pq)) (b.tables pq)).all b.poly pb pq pr

include small in
theorem flex_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexOne S m q := by
  constructor
  · intro all
    exact (flex_budgets b pb).mp fun q pq ↦
      (Target.flex_all b.poly pb pq (poly_height pq) (Family.enough q) small).mp
        (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
  intro one q pq h hh ph room
  exact flex_secure b.poly pq room pb ph small (one _ (poly b.poly pq)) (b.tables pq)

theorem raw_budgets :
    (∀ q : Nat → Nat, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawOne S m q := by
  refine ⟨fun all q pq ↦ raw_one b.poly pq pb (all q pq),fun one q pq ↦ ?_⟩
  exact raw_full b.poly pq (Family.enough q) (one _ (poly b.poly pq)) (b.tables pq)

theorem raw_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → RawOne S m q := by
  constructor
  · intro all
    exact (raw_budgets b pb).mp fun q pq ↦ (Target.raw_ki_iff b.poly pb pq).mp
      (all q pq (Varying.positive q) (Family.enough q))
  intro one q pq h hh room r pr
  exact (raw_full b.poly pq room (one _ (poly b.poly pq)) (b.tables pq)).all b.poly pb pq pr

include small in
theorem raw_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawOne S m q := by
  constructor
  · intro all
    exact (raw_budgets b pb).mp fun q pq ↦
      (Target.raw_all b.poly pb pq (poly_height pq) (Family.enough q) small).mp
        (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
  intro one q pq h hh ph room
  exact raw_secure b.poly pq room pb ph small (one _ (poly b.poly pq)) (b.tables pq)

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
