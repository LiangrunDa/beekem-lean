module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortTransfer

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

namespace Small

open Finset
open TracePlan (chosen required roster members LocalPeers)
open Transfer.Output (Sub never)
open Shape (witness High Curve)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok ph small

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

theorem flex_seven (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 6) :
    FlexAll hh S m q ↔ ∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (unseen q b) :=
  ⟨fun all _ ↦ Transfer.flex_necessary ((Target.flex_all pm ok.bits pq ph room small).mp all),
    fun tests ↦ (flex_mixed pm pq room ok ph small sec (short_bound pq few)).mpr
      fun j ↦ (short few j).flex pq (tests (partner j))⟩

theorem flex_four (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) :
    FlexAll hh S m q := by
  obtain ⟨l,late⟩ := few
  have seven : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 6 :=
    ⟨l,fun z hz ↦ (late z hz).imp_right fun le ↦ le.trans (by decide)⟩
  apply (flex_seven (hh := hh) pm pq room ok ph small sec seven).mpr
  intro b
  exact (four (q := q) ⟨l,late⟩ b).flex pq Transfer.Output.flex_never

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_seven (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 6) :
    RawAll hh S m q ↔ ∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (unseen q b) :=
  ⟨fun all _ ↦ Transfer.raw_necessary ((Target.raw_all pm ok.bits pq ph room small).mp all),
    fun tests ↦ (raw_mixed pm pq room ok ph small sec out (short_bound pq few)).mpr
      fun j ↦ (short few j).raw pq (tests (partner j))⟩

theorem raw_four (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) :
    RawAll hh S m q := by
  obtain ⟨l,late⟩ := few
  have seven : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 6 :=
    ⟨l,fun z hz ↦ (late z hz).imp_right fun le ↦ le.trans (by decide)⟩
  apply (raw_seven (hh := hh) pm pq room ok ph small sec out seven).mpr
  intro b
  exact (four (q := q) ⟨l,late⟩ b).raw pq Transfer.Output.raw_never

end

end Small

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
