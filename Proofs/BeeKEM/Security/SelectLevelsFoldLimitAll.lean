module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitGrowth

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

namespace Limit

open Attention (Law mass mass_mono Compares SlowClose SlowSmall OftenSmall Slowly)
open Concentration (Weights miss)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {R : Nat → Nat} {a b z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_canonical :
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) ∧
    (∀ q, ∀ pq : PolyBound q, ∀ T : FlexCase P bits m q, OftenSmall q
        (fun R ↦ flexEvent (Varying.positive q) S T (tail (flexLaw (Varying.positive q) S T) T.d pq R))) :=
  flex_principle pm ok sec
    (goal := fun q pq ↦ ∀ T : FlexCase P bits m q, OftenSmall q
        (fun R ↦ flexEvent (Varying.positive q) S T (tail (flexLaw (Varying.positive q) S T) T.d pq R)))
    (fun q pq ↦ flex_test pm pq (Family.enough q))

theorem flex_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) ∧
    (∀ q, ∀ pq : PolyBound q, ∀ T : FlexCase P bits m q, OftenSmall q
        (fun R ↦ flexEvent (Varying.positive q) S T (tail (flexLaw (Varying.positive q) S T) T.d pq R))) :=
  (flex_canonical_ki pm ok).trans (flex_canonical pm ok sec)

include small in
theorem flex_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) ∧
    (∀ q, ∀ pq : PolyBound q, ∀ T : FlexCase P bits m q, OftenSmall q
        (fun R ↦ flexEvent (Varying.positive q) S T (tail (flexLaw (Varying.positive q) S T) T.d pq R))) :=
  (flex_canonical_all pm ok small).trans (flex_canonical pm ok sec)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ a : PlainRun P bits m q,
      RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_canonical :
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) ∧
    (∀ q, ∀ pq : PolyBound q, ∀ A : RawCase P bits m q, OftenSmall q
        (fun R ↦ rawEvent (Varying.positive q) S A (tail (rawLaw (Varying.positive q) S A) A.d pq R))) :=
  raw_principle pm ok sec out
    (goal := fun q pq ↦ ∀ A : RawCase P bits m q, OftenSmall q
        (fun R ↦ rawEvent (Varying.positive q) S A (tail (rawLaw (Varying.positive q) S A) A.d pq R)))
    (fun q pq ↦ raw_test pm pq (Family.enough q))

theorem raw_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) ∧
    (∀ q, ∀ pq : PolyBound q, ∀ A : RawCase P bits m q, OftenSmall q
        (fun R ↦ rawEvent (Varying.positive q) S A (tail (rawLaw (Varying.positive q) S A) A.d pq R))) :=
  (raw_canonical_ki pm ok).trans (raw_canonical pm ok sec out)

include small in
theorem raw_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) ∧
    (∀ q, ∀ pq : PolyBound q, ∀ A : RawCase P bits m q, OftenSmall q
        (fun R ↦ rawEvent (Varying.positive q) S A (tail (rawLaw (Varying.positive q) S A) A.d pq R))) :=
  (raw_canonical_all pm ok small).trans (raw_canonical pm ok sec out)

end

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
