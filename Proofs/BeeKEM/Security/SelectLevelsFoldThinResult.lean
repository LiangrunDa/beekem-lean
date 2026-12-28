module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThinTarget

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

theorem flex_reports (size : localViews u) :
    Transfer.FlexTarget hh S u ↔
      ∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (meet u (report q b)) := by
  refine ⟨fun test _ ↦ (Transfer.meet_left ..).flex pq test,fun tests ↦ ?_⟩
  apply (flex_adds pm pq room ok sec size.few).mpr
  apply (LocalTests.flex_denied_iff pm pq).mpr
  intro j
  exact (size.reported j).flex pq (tests (Small.partner j))

theorem flex_dark (size : localViews u) (valid : covered u) :
    Transfer.FlexTarget hh S u ↔
      ∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (meet u (dark q b)) :=
  ⟨fun test _ ↦ (Transfer.meet_left ..).flex pq test,
    fun tests ↦ (flex_reports pm pq room ok sec size).mpr
      fun b ↦ (valid.dark b).flex pq (tests b)⟩

theorem flex_seen (size : localViews u) (valid : covered u) (good : seenUpdates u) :
    Transfer.FlexTarget hh S u :=
  (flex_dark pm pq room ok sec size valid).mpr
    fun b ↦ (visible good b).flex pq Transfer.Output.flex_never

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_reports (size : localViews u) :
    Transfer.RawTarget hh S u ↔
      ∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (meet u (report q b)) := by
  refine ⟨fun test _ ↦ (Transfer.meet_left ..).raw pq test,fun tests ↦ ?_⟩
  apply (raw_adds pm pq room ok sec out size.few).mpr
  apply (LocalTests.raw_denied_iff pm pq).mpr
  intro j
  exact (size.reported j).raw pq (tests (Small.partner j))

theorem raw_dark (size : localViews u) (valid : covered u) :
    Transfer.RawTarget hh S u ↔
      ∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (meet u (dark q b)) :=
  ⟨fun test _ ↦ (Transfer.meet_left ..).raw pq test,
    fun tests ↦ (raw_reports pm pq room ok sec out size).mpr
      fun b ↦ (valid.dark b).raw pq (tests b)⟩

theorem raw_seen (size : localViews u) (valid : covered u) (good : seenUpdates u) :
    Transfer.RawTarget hh S u :=
  (raw_dark pm pq room ok sec out size valid).mpr
    fun b ↦ (visible good b).raw pq Transfer.Output.raw_never

end

end Past

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
