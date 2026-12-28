module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShapeTail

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

namespace Shape

open Native
open Cuts (Full price)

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

theorem flex_profile (x : Profile m q)
    (highTests : ∀ J : Curve m q, High J → Transfer.FlexTarget hh S (witness J)) :
    Transfer.FlexPass hh S (exactly pm pq (always x)) := by
  intro C w hit
  apply cut _ (fun z ↦ bill (x z))
  · intro b
    have pass := flex_prices (hh := hh) pm pq room ok (Limit.power b) sec
    exact pass.on pm pq ok.bits C w hit (fun z ↦ bill (x z) ≤ z^b)
      (fun _ le _ good ↦ under pm pq le good)
  intro R grow
  have start := flex_prices (hh := hh) pm pq room ok (PolyBound.const 0) sec
  have pass := start.restrict pm pq ok.bits (relative pm pq (tail x R))
    (highTests _ (high x grow))
  exact pass.on pm pq ok.bits C w hit (fun z ↦ z^(R z) < bill (x z))
    (fun z lt _ good ↦ same pm pq (by simp only [tail,always,ite_eq_left lt]) good)

theorem flex_pass (highTests : ∀ J : Curve m q, High J → Transfer.FlexTarget hh S (witness J)) :
    Transfer.FlexPass hh S (fullCheck pm pq) :=
  (division pm pq).flex_pass pq fun j ↦
    flex_profile pm pq room ok sec (decode pm pq j) highTests

include ph small in
theorem flex_all :
    FlexAll hh S m q ↔ Transfer.FlexTarget hh S (CountTests.denied m q) ∧
      ∀ J : Curve m q, High J → Transfer.FlexTarget hh S (witness J) := by
  constructor
  · intro all
    have test := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨Transfer.flex_necessary test,fun _ _ ↦ Transfer.flex_necessary test⟩
  rintro ⟨denied,highTests⟩
  exact ((flex_pass pm pq room ok sec highTests).full pm pq room ok.bits ph small
    (full_inc pm pq)).mpr denied

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_profile (x : Profile m q)
    (highTests : ∀ J : Curve m q, High J → Transfer.RawTarget hh S (witness J)) :
    Transfer.RawPass hh S (exactly pm pq (always x)) := by
  intro C w hit
  apply cut _ (fun z ↦ bill (x z))
  · intro b
    have pass := raw_prices (hh := hh) pm pq room ok (Limit.power b) sec out
    exact pass.on pm pq ok.bits C w hit (fun z ↦ bill (x z) ≤ z^b)
      (fun _ le _ good ↦ under pm pq le good)
  intro R grow
  have start := raw_prices (hh := hh) pm pq room ok (PolyBound.const 0) sec out
  have pass := start.restrict pm pq ok.bits (relative pm pq (tail x R))
    (highTests _ (high x grow))
  exact pass.on pm pq ok.bits C w hit (fun z ↦ z^(R z) < bill (x z))
    (fun z lt _ good ↦ same pm pq (by simp only [tail,always,ite_eq_left lt]) good)

theorem raw_pass (highTests : ∀ J : Curve m q, High J → Transfer.RawTarget hh S (witness J)) :
    Transfer.RawPass hh S (fullCheck pm pq) :=
  (division pm pq).raw_pass pq fun j ↦
    raw_profile pm pq room ok sec out (decode pm pq j) highTests

include ph small in
theorem raw_all :
    RawAll hh S m q ↔ Transfer.RawTarget hh S (CountTests.denied m q) ∧
      ∀ J : Curve m q, High J → Transfer.RawTarget hh S (witness J) := by
  constructor
  · intro all
    have test := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨Transfer.raw_necessary test,fun _ _ ↦ Transfer.raw_necessary test⟩
  rintro ⟨denied,highTests⟩
  exact ((raw_pass pm pq room ok sec out highTests).full pm pq room ok.bits ph small
    (full_inc pm pq)).mpr denied

end

end Shape

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
