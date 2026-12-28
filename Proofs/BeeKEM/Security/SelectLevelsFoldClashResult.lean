module

public import Proofs.BeeKEM.Security.SelectLevelsFoldClashGroup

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Conflict

open TracePlan (chosen required)
open Neighborhood (Coord)
open Wide.Select.Meter (first_value first_steps)

theorem unique {j l : Choice m q} {z k : Nat} {i : Slot (q z)} {t : Transcript (User (m z))}
    (x : first j z k i t) (y : first l z k i t) : j z = l z :=
  le_antisymm (le_of_not_gt fun gt ↦ x.2.2 _ gt y.2.1) (le_of_not_gt fun gt ↦ y.2.2 _ gt x.2.1)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq

theorem flex_denied (tests : ∀ j : Choice m q, Transfer.FlexTarget hh S (first j)) :
    Transfer.FlexTarget hh S (CountTests.denied m q) :=
  (classes pm pq).flex pq tests

include room ok ph small in
theorem flex_all (sec : WithRegistration S q reveal (flex pm pq S)) :
    FlexAll hh S m q ↔
      (∀ j : Choice m q, Transfer.FlexTarget hh S (first j)) ∧
      ∀ J : Shape.Curve m q, Shape.High J → Transfer.FlexTarget hh S (Shape.witness J) := by
  constructor
  · intro all
    have test := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ Transfer.flex_necessary test,fun _ _ ↦ Transfer.flex_necessary test⟩
  rintro ⟨denied,highTests⟩
  exact (Shape.flex_all pm pq room ok ph small sec).mpr ⟨flex_denied pm pq denied,highTests⟩

include room ok ph small in
theorem flex_bounded (sec : WithRegistration S q reveal (flex pm pq S)) (few : PolyBound (CountTests.limit q)) :
    FlexAll hh S m q ↔ ∀ j : Choice m q, Transfer.FlexTarget hh S (first j) :=
  ⟨fun all _ ↦ Transfer.flex_necessary ((Target.flex_all pm ok.bits pq ph room small).mp all),
    fun tests ↦ (Static.flex_bounded pm pq room ok ph small sec few).mpr
      (flex_denied pm pq tests)⟩

theorem raw_denied (tests : ∀ j : Choice m q, Transfer.RawTarget hh S (first j)) :
    Transfer.RawTarget hh S (CountTests.denied m q) :=
  (classes pm pq).raw pq tests

include room ok ph small in
theorem raw_all (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J)) :
    RawAll hh S m q ↔
      (∀ j : Choice m q, Transfer.RawTarget hh S (first j)) ∧
      ∀ J : Shape.Curve m q, Shape.High J → Transfer.RawTarget hh S (Shape.witness J) := by
  constructor
  · intro all
    have test := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ Transfer.raw_necessary test,fun _ _ ↦ Transfer.raw_necessary test⟩
  rintro ⟨denied,highTests⟩
  exact (Shape.raw_all pm pq room ok ph small sec out).mpr ⟨raw_denied pm pq denied,highTests⟩

include room ok ph small in
theorem raw_bounded (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J)) (few : PolyBound (CountTests.limit q)) :
    RawAll hh S m q ↔ ∀ j : Choice m q, Transfer.RawTarget hh S (first j) :=
  ⟨fun all _ ↦ Transfer.raw_necessary ((Target.raw_all pm ok.bits pq ph room small).mp all),
    fun tests ↦ (Static.raw_bounded pm pq room ok ph small sec out few).mpr
      (raw_denied pm pq tests)⟩

end Conflict

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
