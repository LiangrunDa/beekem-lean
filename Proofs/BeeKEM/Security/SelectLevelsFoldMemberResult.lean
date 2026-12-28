module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberHigh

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

namespace Past

open Transfer (meet)
open Transfer.Output (Sub never)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable {u v : Many.Test m q} {R : Nat → Nat}

open Accounting (adds)
open TracePlan (roster members people)

theorem invitations.none (few : invitations u 0) : clear u := by
  obtain ⟨N,late⟩ := few
  refine ⟨N,fun z k hz pos cap i t run hit yes ↦ ?_⟩
  have one : (people i t).card ≤ 1 := (Accounting.people_adds i t).trans
    (Nat.succ_le_succ (late hz pos cap run hit yes))
  have vis := run.sees_pair hit.2.2 (one.trans (by decide))
  apply (run.peer_full hit vis).mpr
  rw [TracePlan.initial_clear_iff]
  intro b active
  have sub : ({Sum.inl b, Sum.inr i} : Finset (Neighborhood.Coord (m z) (q z))) ⊆ roster i t :=
    Finset.insert_subset active (Finset.singleton_subset_iff.mpr (Subview.self_roster run hit.2.2))
  have bound := (Finset.card_le_card sub).trans
    ((Finset.card_image_le (f := TracePlan.address i t) (s := members i t)).trans
      ((Finset.card_le_card (run.members_people hit.2.2)).trans one))
  simp at bound

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

theorem flex_adds {d : Nat} (few : invitations u d) :
    Transfer.FlexTarget hh S u ↔ Transfer.FlexTarget hh S (denied u) :=
  flex_fee pm pq room ok sec (few.cost pq)

theorem flex_no_adds (few : invitations u 0) : Transfer.FlexTarget hh S u :=
  (flex_adds pm pq room ok sec few).mpr (few.none.empty.flex pq Transfer.Output.flex_never)

include ph small in
theorem flex_growth :
    FlexAll hh S m q ↔
      (∀ j : Conflict.Choice m q, Transfer.FlexTarget hh S (Conflict.first j)) ∧
      ∀ J : Shape.Curve m q, Shape.High J → ∀ R, Growing R →
        Transfer.FlexTarget hh S (growing J R) := by
  constructor
  · intro all
    have test := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ Transfer.flex_necessary test,fun _ _ _ _ ↦ Transfer.flex_necessary test⟩
  rintro ⟨clash,rest⟩
  apply (Conflict.flex_all pm pq room ok ph small sec).mpr
  refine ⟨clash,fun J high ↦ ?_⟩
  obtain ⟨R,rise,sub⟩ := high_sub pq high
  exact sub.flex pq (rest J high R rise)

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_adds {d : Nat} (few : invitations u d) :
    Transfer.RawTarget hh S u ↔ Transfer.RawTarget hh S (denied u) :=
  raw_fee pm pq room ok sec out (few.cost pq)

theorem raw_no_adds (few : invitations u 0) : Transfer.RawTarget hh S u :=
  (raw_adds pm pq room ok sec out few).mpr (few.none.empty.raw pq Transfer.Output.raw_never)

include ph small in
theorem raw_growth :
    RawAll hh S m q ↔
      (∀ j : Conflict.Choice m q, Transfer.RawTarget hh S (Conflict.first j)) ∧
      ∀ J : Shape.Curve m q, Shape.High J → ∀ R, Growing R →
        Transfer.RawTarget hh S (growing J R) := by
  constructor
  · intro all
    have test := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ Transfer.raw_necessary test,fun _ _ _ _ ↦ Transfer.raw_necessary test⟩
  rintro ⟨clash,rest⟩
  apply (Conflict.raw_all pm pq room ok ph small sec out).mpr
  refine ⟨clash,fun J high ↦ ?_⟩
  obtain ⟨R,rise,sub⟩ := high_sub pq high
  exact sub.raw pq (rest J high R rise)

end

end Past

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
