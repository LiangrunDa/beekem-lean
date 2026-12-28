module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreRem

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (ok : S.Fast)
    (small : Negligible S.honestError)

variable {e : ∀ q, PolyBound q → Target.Selectors m q → PublicEvent m}
    (miss : ∀ q pq d, Remainder d (e q pq d))

include pm ok miss

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_general_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) ∧
    (∀ q : Nat → Nat, ∀ pq : PolyBound q, ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ T : FlexCase P bits m q,
        WindowSmall q (flexEvent hh S T (e q pq T.d))) := by
  have one (pass : (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q)) (q : Nat → Nat) (pq : PolyBound q) :
      Immediate.FlexCheck S m q :=
    flex_check pm pq ok (sec q pq) ((flex_refusal pm pq (Family.enough q) ok (sec q pq)).mpr (pass q pq))
  constructor
  · intro all
    have pass : (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) := by
      intro q pq
      apply (flex_refusal pm pq (Family.enough q) ok (sec q pq)).mp
      apply flex_necessary pm pq (Family.enough q) ok (sec q pq)
      exact (Target.flex_ki_iff pm ok.bits pq).mp
        (all q pq (Varying.positive q) (Family.enough q))
    refine ⟨pass,?_⟩
    intro q pq h hh room
    exact (flex_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mp
      ((Target.flex_ki_iff pm ok.bits pq).mp (all q pq hh room))
  rintro ⟨pass,rest⟩ q pq h hh room
  apply (Target.flex_ki_iff pm ok.bits pq).mpr
  exact (flex_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mpr
    (rest q pq hh room)

include small in
theorem flex_general_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) ∧
    (∀ q : Nat → Nat, ∀ pq : PolyBound q, ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ T : FlexCase P bits m q,
        WindowSmall q (flexEvent hh S T (e q pq T.d))) := by
  have one (pass : (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q)) (q : Nat → Nat) (pq : PolyBound q) :
      Immediate.FlexCheck S m q :=
    flex_check pm pq ok (sec q pq) ((flex_refusal pm pq (Family.enough q) ok (sec q pq)).mpr (pass q pq))
  constructor
  · intro all
    have pass : (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) := by
      intro q pq
      apply (flex_refusal pm pq (Family.enough q) ok (sec q pq)).mp
      apply flex_necessary pm pq (Family.enough q) ok (sec q pq)
      exact (Target.flex_all pm ok.bits pq (poly_height pq) (Family.enough q) small).mp
        (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
    refine ⟨pass,?_⟩
    intro q pq h hh ph room
    exact (flex_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mp
      ((Target.flex_all pm ok.bits pq ph room small).mp (all q pq hh ph room))
  rintro ⟨pass,rest⟩ q pq h hh ph room
  apply (Target.flex_all pm ok.bits pq ph room small).mpr
  exact (flex_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mpr
    (rest q pq hh ph room)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ a : PlainRun P bits m q,
      RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_general_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) ∧
    (∀ q : Nat → Nat, ∀ pq : PolyBound q, ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ A : RawCase P bits m q,
        WindowSmall q (rawEvent hh S A (e q pq A.d))) := by
  have one (pass : (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q)) (q : Nat → Nat) (pq : PolyBound q) :
      Immediate.RawCheck S m q :=
    raw_check pm pq ok (sec q pq) (out q pq) ((raw_refusal pm pq (Family.enough q) ok (sec q pq) (out q pq)).mpr (pass q pq))
  constructor
  · intro all
    have pass : (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) := by
      intro q pq
      apply (raw_refusal pm pq (Family.enough q) ok (sec q pq) (out q pq)).mp
      apply raw_necessary pm pq (Family.enough q) ok (sec q pq) (out q pq)
      exact (Target.raw_ki_iff pm ok.bits pq).mp
        (all q pq (Varying.positive q) (Family.enough q))
    refine ⟨pass,?_⟩
    intro q pq h hh room
    exact (raw_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mp
      ((Target.raw_ki_iff pm ok.bits pq).mp (all q pq hh room))
  rintro ⟨pass,rest⟩ q pq h hh room
  apply (Target.raw_ki_iff pm ok.bits pq).mpr
  exact (raw_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mpr
    (rest q pq hh room)

include small in
theorem raw_general_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) ∧
    (∀ q : Nat → Nat, ∀ pq : PolyBound q, ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ A : RawCase P bits m q,
        WindowSmall q (rawEvent hh S A (e q pq A.d))) := by
  have one (pass : (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q)) (q : Nat → Nat) (pq : PolyBound q) :
      Immediate.RawCheck S m q :=
    raw_check pm pq ok (sec q pq) (out q pq) ((raw_refusal pm pq (Family.enough q) ok (sec q pq) (out q pq)).mpr (pass q pq))
  constructor
  · intro all
    have pass : (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) := by
      intro q pq
      apply (raw_refusal pm pq (Family.enough q) ok (sec q pq) (out q pq)).mp
      apply raw_necessary pm pq (Family.enough q) ok (sec q pq) (out q pq)
      exact (Target.raw_all pm ok.bits pq (poly_height pq) (Family.enough q) small).mp
        (all q pq (Varying.positive q) (poly_height pq) (Family.enough q))
    refine ⟨pass,?_⟩
    intro q pq h hh ph room
    exact (raw_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mp
      ((Target.raw_all pm ok.bits pq ph room small).mp (all q pq hh ph room))
  rintro ⟨pass,rest⟩ q pq h hh ph room
  apply (Target.raw_all pm ok.bits pq ph room small).mpr
  exact (raw_remainders pm pq room (one pass _ (Forecast.poly pm pq)) (miss q pq)).mpr
    (rest q pq hh ph room)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
