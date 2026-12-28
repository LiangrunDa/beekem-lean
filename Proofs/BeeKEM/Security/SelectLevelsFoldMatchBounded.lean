module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchSuffices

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

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Matching

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (b : Forecast.Bounded m) (ok : S.Fast)
    (small : Negligible S.honestError)

include b ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (Restricted.tagged b.poly (Forecast.poly b.poly pq) S Fixed))
include sec

theorem flex_canonical :
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
    ∀ q, PolyBound q → Restricted.FlexSingle (Varying.positive (expanded m q)) S m (expanded m q) Fixed := by
  constructor
  · intro all q pq c _ _
    exact (all _ (Forecast.poly b.poly pq) _ _ c.val.C.fast c.val.C.before).schedule
      (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass q pq
  exact flex_suffices b.poly pq (Family.enough q) ok (count_poly b pq)
    (sec q pq) (pass q pq)

theorem flex_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    ∀ q, PolyBound q → Restricted.FlexSingle (Varying.positive (expanded m q)) S m (expanded m q) Fixed :=
  (Limit.flex_canonical_ki b.poly ok).trans (flex_canonical b ok sec)

include small in
theorem flex_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    ∀ q, PolyBound q → Restricted.FlexSingle (Varying.positive (expanded m q)) S m (expanded m q) Fixed :=
  (Limit.flex_canonical_all b.poly ok small).trans (flex_canonical b ok sec)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (Restricted.plain b.poly (Forecast.poly b.poly pq) S Fixed))
    (out : ∀ q, ∀ pq : PolyBound q,
      ∀ a : Restricted.PlainSet P bits m (expanded m q) Fixed,
        RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (Restricted.root b.poly (Forecast.poly b.poly pq) S Fixed a))
include sec out

theorem raw_canonical :
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
    ∀ q, PolyBound q → Restricted.RawSingle (Varying.positive (expanded m q)) S m (expanded m q) Fixed := by
  constructor
  · intro all q pq c _ _
    exact (all _ (Forecast.poly b.poly pq) _ _ c.val.C.fast c.val.C.before).schedule
      (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass q pq
  exact raw_suffices b.poly pq (Family.enough q) ok (count_poly b pq)
    (sec q pq) (out q pq) (pass q pq)

theorem raw_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    ∀ q, PolyBound q → Restricted.RawSingle (Varying.positive (expanded m q)) S m (expanded m q) Fixed :=
  (Limit.raw_canonical_ki b.poly ok).trans (raw_canonical b ok sec out)

include small in
theorem raw_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    ∀ q, PolyBound q → Restricted.RawSingle (Varying.positive (expanded m q)) S m (expanded m q) Fixed :=
  (Limit.raw_canonical_all b.poly ok small).trans (raw_canonical b ok sec out)

end

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
