module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitBase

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

variable {goal : ∀ q : Nat → Nat, PolyBound q → Prop}

include pm ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_principle (reduce : ∀ q, ∀ pq : PolyBound q,
    Immediate.FlexCheck S m (expanded m q) →
      (Target.FlexTest (Varying.positive q) S m q ↔ goal q pq)) :
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) ∧ ∀ q pq, goal q pq := by
  have one (pass : (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q)) (q : Nat → Nat) (pq : PolyBound q) :
      Immediate.FlexCheck S m q :=
    flex_check pm pq ok (sec q pq)
      ((flex_refusal pm pq (Family.enough q) ok (sec q pq)).mpr (pass q pq))
  constructor
  · intro all
    have pass : (∀ q : Nat → Nat, PolyBound q → FlexSingle (Varying.positive q) S m q) := by
      intro q pq c _ _
      exact (all q pq c.C.d _ c.C.fast c.C.before).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
    exact ⟨pass,fun q pq ↦ (reduce q pq (one pass _ (Forecast.poly pm pq))).mp (all q pq)⟩
  rintro ⟨pass,yes⟩ q pq
  exact (reduce q pq (one pass _ (Forecast.poly pm pq))).mpr (yes q pq)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ a : PlainRun P bits m q,
      RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_principle (reduce : ∀ q, ∀ pq : PolyBound q,
    Immediate.RawCheck S m (expanded m q) →
      (Target.RawTest (Varying.positive q) S m q ↔ goal q pq)) :
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) ∧ ∀ q pq, goal q pq := by
  have one (pass : (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q)) (q : Nat → Nat) (pq : PolyBound q) :
      Immediate.RawCheck S m q :=
    raw_check pm pq ok (sec q pq) (out q pq)
      ((raw_refusal pm pq (Family.enough q) ok (sec q pq) (out q pq)).mpr (pass q pq))
  constructor
  · intro all
    have pass : (∀ q : Nat → Nat, PolyBound q → RawSingle (Varying.positive q) S m q) := by
      intro q pq c _ _
      exact (all q pq c.C.d _ c.C.fast c.C.before).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
    exact ⟨pass,fun q pq ↦ (reduce q pq (one pass _ (Forecast.poly pm pq))).mp (all q pq)⟩
  rintro ⟨pass,yes⟩ q pq
  exact (reduce q pq (one pass _ (Forecast.poly pm pq))).mpr (yes q pq)

end

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
