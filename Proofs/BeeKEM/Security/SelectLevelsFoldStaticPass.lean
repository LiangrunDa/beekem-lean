module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticRun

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem flex_pass (sec : WithRegistration S q reveal (flex pm pq S)) (D : Book m q) :
    Transfer.FlexPass hh S (condition pq (rules pm pq (D.rules pq))) := by
  obtain ⟨sparse,checked⟩ := Folded.Threshold.checked ok.bits sec
  apply (OnePolicy.division pm pq (D.rules pq)).flex_pass pq
  intro a X w hit
  change Transfer.FlexFixed (condition pq (rules pm pq
    (OnePolicy.pick (D.rules pq) pq a).menu)) w X.player at hit
  rw [D.pick pq a] at hit
  let J : FlexRun P bits pm pq :=
    ⟨fun z ↦ D.get z (finSuccEquiv (D.size z) (a z)),X,w,hit⟩
  exact OnePolicy.flex_local pm pq room ok sparse (solo pq J.F) X w hit (checked J)

theorem raw_pass (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J)) (D : Book m q) :
    Transfer.RawPass hh S (condition pq (rules pm pq (D.rules pq))) := by
  obtain ⟨sparse,checked⟩ := Folded.Threshold.checked ok.bits sec
  apply (OnePolicy.division pm pq (D.rules pq)).raw_pass pq
  intro a X w hit
  change Transfer.RawFixed (condition pq (rules pm pq
    (OnePolicy.pick (D.rules pq) pq a).menu)) w X.player at hit
  rw [D.pick pq a] at hit
  let J : RawRun P bits pm pq :=
    ⟨fun z ↦ D.get z (finSuccEquiv (D.size z) (a z)),X,w,hit⟩
  exact OnePolicy.raw_local pm pq room ok sparse (solo pq J.F) X w hit (checked J) (out J)

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
