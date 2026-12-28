module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAxisBranch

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

namespace LocalTests

open Transfer (meet Classes)
open Transfer.Output (active Sub)
open Shape (High witness)
open Wide.Select.Meter (first_value)

variable {u v : Many.Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq room ok

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

theorem flex_free (tests : ∀ J : Shape.Curve m q, High J →
    Transfer.FlexTarget hh S (meet u (witness J))) :
    Transfer.FlexTarget hh S (meet u (free m q)) := by
  apply ((counts pm pq).keep u).flex pq
  intro j
  let x := Shape.decode pm pq j
  change Transfer.FlexTarget hh S (priced u x)
  apply Transfer.flex_cut pq (fun z ↦ Shape.bill (x z))
  · intro b
    apply (Past.flex_fee pm pq room ok sec (affordable x b)).mpr
    exact (clear x _).empty.flex pq Transfer.Output.flex_never
  intro R rise
  exact (on_tail x R).flex pq (tests _ (Shape.high x rise))

theorem flex_iff :
    Transfer.FlexTarget hh S u ↔
      (∀ j : Conflict.Choice m q, Transfer.FlexTarget hh S (meet u (Conflict.first j))) ∧
      ∀ J : Shape.Curve m q, High J → Transfer.FlexTarget hh S (meet u (witness J)) :=
  ⟨fun test ↦ ⟨fun _ ↦ (Transfer.meet_left ..).flex pq test,
      fun _ _ ↦ (Transfer.meet_left ..).flex pq test⟩,
    fun tests ↦ flex_branches pm pq (flex_bad pm pq tests.1)
      (flex_free pm pq room ok sec tests.2)⟩

theorem flex_growth :
    Transfer.FlexTarget hh S u ↔
      (∀ j : Conflict.Choice m q, Transfer.FlexTarget hh S (meet u (Conflict.first j))) ∧
      ∀ J : Shape.Curve m q, High J → ∀ R, Growing R →
        Transfer.FlexTarget hh S (meet u (Past.growing J R)) := by
  constructor
  · intro hit
    exact ⟨fun _ ↦ (Transfer.meet_left ..).flex pq hit,
      fun _ _ _ _ ↦ (Transfer.meet_left ..).flex pq hit⟩
  rintro ⟨bad,large⟩
  apply (flex_iff pm pq room ok sec).mpr
  refine ⟨bad,fun J high ↦ ?_⟩
  obtain ⟨R,rise,sub⟩ := Past.high_sub pq high
  exact (sub.meet u).flex pq (large J high R rise)

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_free (tests : ∀ J : Shape.Curve m q, High J →
    Transfer.RawTarget hh S (meet u (witness J))) :
    Transfer.RawTarget hh S (meet u (free m q)) := by
  apply ((counts pm pq).keep u).raw pq
  intro j
  let x := Shape.decode pm pq j
  change Transfer.RawTarget hh S (priced u x)
  apply Transfer.raw_cut pq (fun z ↦ Shape.bill (x z))
  · intro b
    apply (Past.raw_fee pm pq room ok sec out (affordable x b)).mpr
    exact (clear x _).empty.raw pq Transfer.Output.raw_never
  intro R rise
  exact (on_tail x R).raw pq (tests _ (Shape.high x rise))

theorem raw_iff :
    Transfer.RawTarget hh S u ↔
      (∀ j : Conflict.Choice m q, Transfer.RawTarget hh S (meet u (Conflict.first j))) ∧
      ∀ J : Shape.Curve m q, High J → Transfer.RawTarget hh S (meet u (witness J)) :=
  ⟨fun test ↦ ⟨fun _ ↦ (Transfer.meet_left ..).raw pq test,
      fun _ _ ↦ (Transfer.meet_left ..).raw pq test⟩,
    fun tests ↦ raw_branches pm pq (raw_bad pm pq tests.1)
      (raw_free pm pq room ok sec out tests.2)⟩

theorem raw_growth :
    Transfer.RawTarget hh S u ↔
      (∀ j : Conflict.Choice m q, Transfer.RawTarget hh S (meet u (Conflict.first j))) ∧
      ∀ J : Shape.Curve m q, High J → ∀ R, Growing R →
        Transfer.RawTarget hh S (meet u (Past.growing J R)) := by
  constructor
  · intro hit
    exact ⟨fun _ ↦ (Transfer.meet_left ..).raw pq hit,
      fun _ _ _ _ ↦ (Transfer.meet_left ..).raw pq hit⟩
  rintro ⟨bad,large⟩
  apply (raw_iff pm pq room ok sec out).mpr
  refine ⟨bad,fun J high ↦ ?_⟩
  obtain ⟨R,rise,sub⟩ := Past.high_sub pq high
  exact (sub.meet u).raw pq (large J high R rise)

end

end LocalTests

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
