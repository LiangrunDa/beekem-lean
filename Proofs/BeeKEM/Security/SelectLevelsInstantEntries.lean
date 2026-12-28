module

public import Proofs.BeeKEM.Security.SelectLevelsInstantTransfer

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)

    (pL : PolyBound L)

include pm pq room

include pL in
theorem flex_slots (one : FlexCheck S m (expanded m q)) (T : FlexCase P bits m q) :
    Separation.Entries (Separation.flexRows (L := L) hh S T.d T.player) := by
  intro w d
  let c := fun z ↦ FilterBook.rule (m z) (T.d z).2.2.1 (d z)
  let F : Tests m := fun z ↦ FilterBook.test (m := m z) (T.d z).2.2.1 (w.win z) (d z)
  have paid : Paid q F := ⟨_,FilterBook.fee_poly pm pq pL,fun z ↦ FilterBook.priced _ _ _⟩
  have tiny := flex_apply pm pq w c F one T.fast paid
    (Separation.tagged S.fill w T.d d T.player) (fun z ↦ Separation.flex_player S.fill w T.d d 0 z)
  simpa only [magnitude,Separation.flex_total hh S room w T.d d T.before] using tiny

theorem flex_plans (one : FlexCheck S m (expanded m q)) (T : FlexCase P bits m q) :
    Forecast.Entries (Forecast.flexRows hh S T.d T.player) := by
  intro w d
  let c := fun z ↦ Reserve.values (d z)
  let F : Tests m := fun z ↦ Reserve.test (c z) (w.win z) (T.d z).2.2.1.val
  have paid : Paid q F := ⟨_,Reserve.fee_poly pm (pq.add (PolyBound.const 1)),fun z ↦ Reserve.priced _ _ _ _⟩
  have tiny := flex_apply pm pq w c F one T.fast paid
    (Forecast.tagged S.fill w T.d d T.player) (fun z ↦ Forecast.flex_player S.fill w T.d d 0 z)
  simpa only [magnitude,Forecast.flex_total hh S room w T.d d T.before] using tiny

include pL in
theorem raw_slots (one : RawCheck S m (expanded m q)) (A : RawCase P bits m q) :
    Separation.Entries (Separation.rawRows (L := L) hh S A.d A.player) := by
  intro w d
  let c := fun z ↦ FilterBook.rule (m z) (A.d z).2.2.1 (d z)
  let F : Tests m := fun z ↦ FilterBook.test (m := m z) (A.d z).2.2.1 (w.win z) (d z)
  have paid : Paid q F := ⟨_,FilterBook.fee_poly pm pq pL,fun z ↦ FilterBook.priced _ _ _⟩
  have tiny := raw_apply pm pq w c F one A.fast paid
    (Separation.original S.fill w A.d d A.player) (fun z ↦ Separation.raw_player S.fill w A.d d 0 z)
  simpa only [magnitude,Separation.raw_total hh S room w A.d d A.before] using tiny

theorem raw_plans (one : RawCheck S m (expanded m q)) (A : RawCase P bits m q) :
    Forecast.Entries (Forecast.rawRows hh S A.d A.player) := by
  intro w d
  let c := fun z ↦ Reserve.values (d z)
  let F : Tests m := fun z ↦ Reserve.test (c z) (w.win z) (A.d z).2.2.1.val
  have paid : Paid q F := ⟨_,Reserve.fee_poly pm (pq.add (PolyBound.const 1)),fun z ↦ Reserve.priced _ _ _ _⟩
  have tiny := raw_apply pm pq w c F one A.fast paid
    (Forecast.original S.fill w A.d d A.player) (fun z ↦ Forecast.raw_player S.fill w A.d d 0 z)
  simpa only [magnitude,Forecast.raw_total hh S room w A.d d A.before] using tiny

end Immediate

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
