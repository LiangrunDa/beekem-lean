module

public import Proofs.BeeKEM.Security.SelectLevelsFilterAll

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

namespace Separation

open Forecast (expanded longer upper Memory FlexOne RawOne)
open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (pL : PolyBound L) (pos : ∀ z, 0 < L z)
    (pb : PolyBound bits) (ph : PolyBound h) (small : Negligible S.honestError)

theorem short_cut (size : PolyBound (fun z ↦ 2^(q z+1))) (a : Target.Selectors m q) :
    PolyBound (fun z ↦ 2^((a z).2.2.1.val+1)) := by
  obtain ⟨c,t,ok⟩ := size
  exact ⟨c,t,fun z hz ↦ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.succ_le_succ (Nat.le_of_lt_succ (a z).2.2.1.isLt))).trans (ok z hz)⟩

include pm

include pq room in
theorem flex_short (one : FlexOne S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    Target.FlexTest hh S m q := by
  intro a σ B fast before
  exact flex_early pm pq room one ⟨σ,a,B,fast,before⟩ (short_cut size a)

include pb ph pq room small in
theorem flex_short_all (one : FlexOne S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    FlexAll hh S m q :=
  (Target.flex_all pm pb pq ph room small).mpr (flex_short pm pq room one size)

include pb pL pos small in
theorem flex_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexOne S m q) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ T : FlexCase P bits m q,
        WindowSmall q (flexEvent hh S T (excess T.d L))) := by
  constructor
  · intro all
    have one (q) (pq : PolyBound q) : FlexOne S m q := by
      intro σ B fast
      exact (all q pq (Varying.positive q) (poly_height pq) (Family.enough q)
        (PolyBound.const 0) B fast).1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
    exact ⟨one,fun q pq {_} hh ph room ↦
      (flex_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mp
        (all q pq hh ph room)⟩
  rintro ⟨one,heavy⟩ q pq h hh ph room
  exact (flex_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mpr
    (heavy q pq hh ph room)

include pq room in
theorem raw_short (one : RawOne S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    Target.RawTest hh S m q := by
  intro a σ B fast before
  exact raw_early pm pq room one ⟨σ,a,B,fast,before⟩ (short_cut size a)

include pb ph pq room small in
theorem raw_short_all (one : RawOne S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    RawAll hh S m q :=
  (Target.raw_all pm pb pq ph room small).mpr (raw_short pm pq room one size)

include pb pL pos small in
theorem raw_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawOne S m q) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ A : RawCase P bits m q,
        WindowSmall q (rawEvent hh S A (excess A.d L))) := by
  constructor
  · intro all
    have one (q) (pq : PolyBound q) : RawOne S m q := by
      intro σ B fast
      exact (all q pq (Varying.positive q) (poly_height pq) (Family.enough q)
        (PolyBound.const 0) B fast).1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
    exact ⟨one,fun q pq {_} hh ph room ↦
      (raw_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mp
        (all q pq hh ph room)⟩
  rintro ⟨one,heavy⟩ q pq h hh ph room
  exact (raw_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mpr
    (heavy q pq hh ph room)

end Separation

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
