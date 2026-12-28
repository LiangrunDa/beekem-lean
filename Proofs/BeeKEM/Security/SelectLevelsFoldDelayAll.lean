module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayWindows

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Many.Trees.Signed.Leaf.Pack.Column

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
include sec

theorem flex_canonical :
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
    (∀ q, ∀ pq : PolyBound q, FlexCheck pm pq S) ∧
    (∀ q, PolyBound q → Shared.FlexCheck (Varying.positive q) S m q) := by
  have test (q : Nat → Nat) (pq : PolyBound q) :=
    flex_test (hh := Varying.positive q) pm pq (Family.enough q) ok (sec q pq)
  constructor
  · intro all
    have one : ∀ q, ∀ pq : PolyBound q, FlexCheck pm pq S :=
      fun q pq ↦ flex_necessary pm pq (all _ (Forecast.poly pm pq))
    exact ⟨one,fun q pq ↦ (test q pq (one q pq)).mp (all q pq)⟩
  rintro ⟨one,pass⟩ q pq
  exact (test q pq (one q pq)).mpr (pass q pq)

theorem flex_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    (∀ q, ∀ pq : PolyBound q, FlexCheck pm pq S) ∧
    (∀ q, PolyBound q → Shared.FlexCheck (Varying.positive q) S m q) :=
  (Limit.flex_canonical_ki pm ok).trans (flex_canonical pm ok sec)

include small in
theorem flex_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q, ∀ pq : PolyBound q, FlexCheck pm pq S) ∧
    (∀ q, PolyBound q → Shared.FlexCheck (Varying.positive q) S m q) :=
  (Limit.flex_canonical_all pm ok small).trans (flex_canonical pm ok sec)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q,
    WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ J : RawPlan P bits m q,
      RandomBits.Unary.Root S.S S.T (expanded m q) S.e (raw_root pm pq S J))
include sec out

theorem raw_canonical :
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
    (∀ q, ∀ pq : PolyBound q, RawCheck pm pq S) ∧
    (∀ q, PolyBound q → Shared.RawCheck (Varying.positive q) S m q) := by
  have test (q : Nat → Nat) (pq : PolyBound q) :=
    raw_test (hh := Varying.positive q) pm pq (Family.enough q) ok (sec q pq) (out q pq)
  constructor
  · intro all
    have one : ∀ q, ∀ pq : PolyBound q, RawCheck pm pq S :=
      fun q pq ↦ raw_necessary pm pq (all _ (Forecast.poly pm pq))
    exact ⟨one,fun q pq ↦ (test q pq (one q pq)).mp (all q pq)⟩
  rintro ⟨one,pass⟩ q pq
  exact (test q pq (one q pq)).mpr (pass q pq)

theorem raw_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    (∀ q, ∀ pq : PolyBound q, RawCheck pm pq S) ∧
    (∀ q, PolyBound q → Shared.RawCheck (Varying.positive q) S m q) :=
  (Limit.raw_canonical_ki pm ok).trans (raw_canonical pm ok sec out)

include small in
theorem raw_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q, ∀ pq : PolyBound q, RawCheck pm pq S) ∧
    (∀ q, PolyBound q → Shared.RawCheck (Varying.positive q) S m q) :=
  (Limit.raw_canonical_all pm ok small).trans (raw_canonical pm ok sec out)

end

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
