module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchEndpoint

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

def FlexPairs (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ c : Restricted.TaggedSet P bits m q Fixed, FlexPair hh S c →
    Negligible (fun z ↦ flexKI S hh c.val.C.player z 1)

def RawPairs (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ c : Restricted.PlainSet P bits m q Fixed, RawPair hh S c →
    Negligible (fun z ↦ rawKI S hh c.val.C.player q z 1)

theorem bounded (few : ∀ z, m z ≤ 1) : Forecast.Bounded m :=
  ⟨1,0,fun z _ ↦ few z⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (few : ∀ z, m z ≤ 1) (ok : S.Fast)
    (small : Negligible S.honestError)

include few ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (Restricted.tagged (bounded few).poly (Forecast.poly (bounded few).poly pq) S Fixed))
include sec

theorem flex_pair_iff :
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
    ∀ q, PolyBound q → FlexPairs (Varying.positive (expanded m q)) S m (expanded m q) := by
  constructor
  · intro all q pq c _
    exact (all _ (Forecast.poly (bounded few).poly pq) _ _ c.val.C.fast c.val.C.before).schedule
      (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass
  apply (flex_canonical (bounded few) ok sec).mpr
  exact fun q pq c _ mark ↦ pass q pq c (flex_pair few mark)

theorem flex_pair_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    ∀ q, PolyBound q → FlexPairs (Varying.positive (expanded m q)) S m (expanded m q) :=
  (Limit.flex_canonical_ki (bounded few).poly ok).trans (flex_pair_iff few ok sec)

include small in
theorem flex_pair_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    ∀ q, PolyBound q → FlexPairs (Varying.positive (expanded m q)) S m (expanded m q) :=
  (Limit.flex_canonical_all (bounded few).poly ok small).trans (flex_pair_iff few ok sec)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (Restricted.plain (bounded few).poly (Forecast.poly (bounded few).poly pq) S Fixed))
    (out : ∀ q, ∀ pq : PolyBound q,
      ∀ a : Restricted.PlainSet P bits m (expanded m q) Fixed,
        RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (Restricted.root (bounded few).poly (Forecast.poly (bounded few).poly pq) S Fixed a))
include sec out

theorem raw_pair_iff :
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
    ∀ q, PolyBound q → RawPairs (Varying.positive (expanded m q)) S m (expanded m q) := by
  constructor
  · intro all q pq c _
    exact (all _ (Forecast.poly (bounded few).poly pq) _ _ c.val.C.fast c.val.C.before).schedule
      (fun _ ↦ 1) (fun _ ↦ le_rfl)
  intro pass
  apply (raw_canonical (bounded few) ok sec out).mpr
  exact fun q pq c _ mark ↦ pass q pq c (raw_pair few mark)

theorem raw_pair_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    ∀ q, PolyBound q → RawPairs (Varying.positive (expanded m q)) S m (expanded m q) :=
  (Limit.raw_canonical_ki (bounded few).poly ok).trans (raw_pair_iff few ok sec out)

include small in
theorem raw_pair_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    ∀ q, PolyBound q → RawPairs (Varying.positive (expanded m q)) S m (expanded m q) :=
  (Limit.raw_canonical_all (bounded few).poly ok small).trans (raw_pair_iff few ok sec out)

end

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
