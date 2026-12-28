module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchSolo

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

theorem alone_bound (solo : ∃ l, ∀ z ≥ l, m z = 0) : Forecast.Bounded m := by
  obtain ⟨l,le⟩ := solo
  exact ⟨0,l,fun z hz ↦ (le z hz).le⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (solo : ∃ l, ∀ z ≥ l, m z = 0) (ok : S.Fast)
    (small : Negligible S.honestError)

include ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (Restricted.tagged (alone_bound solo).poly (Forecast.poly (alone_bound solo).poly pq) S Fixed))
include sec

theorem flex_alone_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) :=
  (flex_ki (alone_bound solo) ok sec).mpr fun _ _ ↦ flex_eventually solo

include small in
theorem flex_alone_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) :=
  (flex_all (alone_bound solo) ok small sec).mpr fun _ _ ↦ flex_eventually solo

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (Restricted.plain (alone_bound solo).poly (Forecast.poly (alone_bound solo).poly pq) S Fixed))
    (out : ∀ q, ∀ pq : PolyBound q,
      ∀ a : Restricted.PlainSet P bits m (expanded m q) Fixed,
        RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (Restricted.root (alone_bound solo).poly (Forecast.poly (alone_bound solo).poly pq) S Fixed a))
include sec out

theorem raw_alone_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) :=
  (raw_ki (alone_bound solo) ok sec out).mpr fun _ _ ↦ raw_eventually solo

include small in
theorem raw_alone_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) :=
  (raw_all (alone_bound solo) ok small sec out).mpr fun _ _ ↦ raw_eventually solo

end

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
