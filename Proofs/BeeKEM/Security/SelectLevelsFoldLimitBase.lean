module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitSlow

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

theorem flex_canonical_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) := by
  constructor
  · intro all q pq
    exact (Target.flex_ki_iff pm ok.bits pq).mp
      (all q pq (Varying.positive q) (Family.enough q))
  intro all q pq h hh room
  apply (Target.flex_ki_iff pm ok.bits pq).mpr
  exact (flex_test_height (Varying.positive q) hh S (Family.enough q) room).mp (all q pq)

include small in
theorem flex_canonical_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) := by
  constructor
  · intro all q pq
    exact (Target.flex_all pm ok.bits pq (poly_height pq) (Family.enough q) small).mp
      (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
  intro all q pq h hh ph room
  apply (Target.flex_all pm ok.bits pq ph room small).mpr
  exact (flex_test_height (Varying.positive q) hh S (Family.enough q) room).mp (all q pq)

theorem raw_canonical_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) := by
  constructor
  · intro all q pq
    exact (Target.raw_ki_iff pm ok.bits pq).mp
      (all q pq (Varying.positive q) (Family.enough q))
  intro all q pq h hh room
  apply (Target.raw_ki_iff pm ok.bits pq).mpr
  exact (raw_test_height (Varying.positive q) hh S (Family.enough q) room).mp (all q pq)

include small in
theorem raw_canonical_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) := by
  constructor
  · intro all q pq
    exact (Target.raw_all pm ok.bits pq (poly_height pq) (Family.enough q) small).mp
      (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
  intro all q pq h hh ph room
  apply (Target.raw_all pm ok.bits pq ph room small).mpr
  exact (raw_test_height (Varying.positive q) hh S (Family.enough q) room).mp (all q pq)

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
