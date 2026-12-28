module

public import Proofs.BeeKEM.Security.SelectLevelsRedactSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace PublicKeys

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)
variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pr : PolyBound r)

include pm pq ok pr

theorem flex_limits (all : Target.FlexTest hh S m q) (fast : FlexFast T) :
    Disclosure.Single (flexCurve hh S T) q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply single_of_all pq
  intro u
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have bound := (all.all pm ok.bits pq pr (Disclosure.tagged u w T)
    (Disclosure.flex_fast pq fast u w)).schedule w pos
  rw [Phase.Private.flex_eq] at bound
  simpa only [magnitude,Disclosure.flex_curve] using bound

theorem flex_needed (all : Target.FlexTest hh S m q) (fast : FlexFast T) :
    Disclosure.Single (flexValue hh S T) q := by
  apply localize
  intro w
  exact ⟨_,flex_limits pm pq ok pr all (flex_fast pq fast S.fill w),flex_value hh S T w⟩

theorem raw_limits (all : Target.RawTest hh S m q) (fast : RawFast q A) :
    Disclosure.Single (rawCurve hh S q A) q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply single_of_all pq
  intro u
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have bound := (all.all pm ok.bits pq pr (Disclosure.original u w A)
    (Disclosure.raw_fast pq fast u w)).schedule w pos
  rw [Phase.Private.raw_eq] at bound
  simpa only [magnitude,Disclosure.raw_curve] using bound

theorem raw_needed (all : Target.RawTest hh S m q) (fast : RawFast q A) :
    Disclosure.Single (rawValue hh S q A) q := by
  apply localize
  intro w
  exact ⟨_,raw_limits pm pq ok pr all (raw_fast pq fast S.fill w),raw_value hh S A w⟩

end PublicKeys

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
