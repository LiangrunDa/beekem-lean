module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetHigh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (b : Forecast.Bounded m) (ok : S.Fast)
    (small : Negligible S.honestError)

include b ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S (expanded m q) reveal
    (taggedSheets b.poly pq S (ceiling m q)))
include sec

theorem flex_sheets_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexSheets S m q (ceiling m q) := by
  constructor
  · intro all q pq a _ _
    exact (all _ (Forecast.poly b.poly pq) (Varying.positive (expanded m q))
      (Family.enough _) (PolyBound.const 0) a.val.C.player a.val.C.fast).schedule
        (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass q pq h hh room
  exact flex_sheets_suffices b.poly pq room ok (Automatic.ceiling_poly (b.tables pq))
    (sec q pq) (pass q pq)

include small in
theorem flex_sheets_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexSheets S m q (ceiling m q) := by
  constructor
  · intro all q pq a _ _
    have p := Forecast.poly b.poly pq
    exact (all _ p (Varying.positive (expanded m q)) (poly_height p)
      (Family.enough _) (PolyBound.const 0) a.val.C.player a.val.C.fast).1.schedule
        (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass q pq h hh ph room
  apply (Target.flex_all b.poly ok.bits pq ph room small).mpr
  exact (Target.flex_ki_iff b.poly ok.bits pq).mp
    ((flex_sheets_ki b ok sec).mpr pass q pq hh room)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S (expanded m q) reveal
    (plainSheets b.poly pq S (ceiling m q)))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ c : PlainSheet P bits m q (ceiling m q),
      RandomBits.Unary.Root S.S S.T (expanded m q) S.e (sheetRoot b.poly pq S (ceiling m q) c))
include sec out

theorem raw_sheets_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → RawSheets S m q (ceiling m q) := by
  constructor
  · intro all q pq a _ _
    exact (all _ (Forecast.poly b.poly pq) (Varying.positive (expanded m q))
      (Family.enough _) (PolyBound.const 0) a.val.C.player a.val.C.fast).schedule
        (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass q pq h hh room
  exact raw_sheets_suffices b.poly pq room ok (Automatic.ceiling_poly (b.tables pq))
    (sec q pq) (out q pq) (pass q pq)

include small in
theorem raw_sheets_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawSheets S m q (ceiling m q) := by
  constructor
  · intro all q pq a _ _
    have p := Forecast.poly b.poly pq
    exact (all _ p (Varying.positive (expanded m q)) (poly_height p)
      (Family.enough _) (PolyBound.const 0) a.val.C.player a.val.C.fast).1.schedule
        (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass q pq h hh ph room
  apply (Target.raw_all b.poly ok.bits pq ph room small).mpr
  exact (Target.raw_ki_iff b.poly ok.bits pq).mp
    ((raw_sheets_ki b ok sec out).mpr pass q pq hh room)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
