module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderBounded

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

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (ok : S.Fast)
    (pL : PolyBound L) (pos : ∀ z, 0 < L z) (small : Negligible S.honestError)

include pm ok pL pos small

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexRefusal (Varying.positive q) S m q) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ T : FlexCase P bits m q,
        WindowSmall q (flexEvent hh S T (Separation.excess T.d L))) := by
  have iff := Immediate.flex_budgets pm pL pos ok.bits small
  constructor
  · intro all
    refine ⟨fun q pq ↦ ?_,(iff.mp all).2⟩
    exact flex_necessary pm pq (Family.enough q) ok (sec q pq)
      ((Target.flex_all pm ok.bits pq (poly_height pq) (Family.enough q) small).mp
        (all q pq (Varying.positive q) (poly_height pq) (Family.enough q)))
  rintro ⟨pass,high⟩
  exact iff.mpr ⟨fun q pq ↦ flex_check pm pq ok (sec q pq) (pass q pq),high⟩

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ a : PlainRun P bits m q,
      RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawRefusal (Varying.positive q) S m q) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ A : RawCase P bits m q,
        WindowSmall q (rawEvent hh S A (Separation.excess A.d L))) := by
  have iff := Immediate.raw_budgets pm pL pos ok.bits small
  constructor
  · intro all
    refine ⟨fun q pq ↦ ?_,(iff.mp all).2⟩
    exact raw_necessary pm pq (Family.enough q) ok (sec q pq) (out q pq)
      ((Target.raw_all pm ok.bits pq (poly_height pq) (Family.enough q) small).mp
        (all q pq (Varying.positive q) (poly_height pq) (Family.enough q)))
  rintro ⟨pass,high⟩
  exact iff.mpr ⟨fun q pq ↦ raw_check pm pq ok (sec q pq) (out q pq) (pass q pq),high⟩

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
