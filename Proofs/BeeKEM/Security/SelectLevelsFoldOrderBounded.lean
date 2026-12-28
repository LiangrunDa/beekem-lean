module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderLocal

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (b : Forecast.Bounded m) (ok : S.Fast)
    (small : Negligible S.honestError)

include b ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (taggedMenu b.poly pq S))
include sec

theorem flex_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexRefusal (Varying.positive q) S m q := by
  constructor
  · intro all q pq
    apply flex_necessary b.poly pq (Family.enough q) ok (sec q pq)
    exact (Target.flex_ki_iff b.poly ok.bits pq).mp
      (all q pq (Varying.positive q) (Family.enough q))
  intro pass
  exact (Immediate.flex_ki b ok.bits).mpr fun q pq ↦
    flex_check b.poly pq ok (sec q pq) (pass q pq)

include small in
theorem flex_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexRefusal (Varying.positive q) S m q := by
  constructor
  · intro all q pq
    apply flex_necessary b.poly pq (Family.enough q) ok (sec q pq)
    exact (Target.flex_all b.poly ok.bits pq (poly_height pq) (Family.enough q) small).mp
      (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
  intro pass
  exact (Immediate.flex_equiv b ok.bits small).mpr fun q pq ↦
    flex_check b.poly pq ok (sec q pq) (pass q pq)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (plainMenu b.poly pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ a : PlainRun P bits m q,
      RandomBits.Unary.Root S.S S.T q S.e (plainRoot b.poly pq S a))
include sec out

theorem raw_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → RawRefusal (Varying.positive q) S m q := by
  constructor
  · intro all q pq
    apply raw_necessary b.poly pq (Family.enough q) ok (sec q pq) (out q pq)
    exact (Target.raw_ki_iff b.poly ok.bits pq).mp
      (all q pq (Varying.positive q) (Family.enough q))
  intro pass
  exact (Immediate.raw_ki b ok.bits).mpr fun q pq ↦
    raw_check b.poly pq ok (sec q pq) (out q pq) (pass q pq)

include small in
theorem raw_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawRefusal (Varying.positive q) S m q := by
  constructor
  · intro all q pq
    apply raw_necessary b.poly pq (Family.enough q) ok (sec q pq) (out q pq)
    exact (Target.raw_all b.poly ok.bits pq (poly_height pq) (Family.enough q) small).mp
      (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
  intro pass
  exact (Immediate.raw_equiv b ok.bits small).mpr fun q pq ↦
    raw_check b.poly pq ok (sec q pq) (out q pq) (pass q pq)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
