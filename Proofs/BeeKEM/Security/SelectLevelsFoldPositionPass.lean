module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionEmpty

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S) {C : Check m q}

def FlexRest (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Test m q) :=
  ∀ X : FlexCase P bits m q, ∃ p, RealSub q p (single u X.d) ∧
    Residual.Close (totalFlex hh S X.player)
      (fun z k ↦ flexEvent hh S X p z (clipped q z k))

include pm pq room sparse in
theorem flex_pass (rest : FlexRest hh S C.bad) : Transfer.FlexPass hh S (condition pq C) := by
  intro X w hit
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨p,sub,main⟩ := rest X
  obtain ⟨ε,small,le⟩ := close_trans main ((real sub).flex_active pm pq room sparse X)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.flex_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,cut,flex_empty (hh := hh) (S := S) pq X p hit z,sub_zero] using
    le z (w.win z) (w.pos z)

include pm pq room sparse in
theorem flex_transfer (pb : PolyBound bits) (rest : FlexRest hh S C.bad)
    (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (missed C.bad)) z (clipped q z k)) := by
  rw [← excluded pq C]
  exact Transfer.flex_transfer pm pq pr pb _ (flex_pass pm pq room sparse rest) fast

def RawRest (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Test m q) :=
  ∀ X : RawCase P bits m q, ∃ p, RealSub q p (single u X.d) ∧
    Residual.Close (totalRaw m q h hh S X.player)
      (fun z k ↦ rawEvent hh S X p z (clipped q z k))

include pm pq room sparse in
theorem raw_pass (rest : RawRest hh S C.bad) : Transfer.RawPass hh S (condition pq C) := by
  intro X w hit
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨p,sub,main⟩ := rest X
  obtain ⟨ε,small,le⟩ := close_trans main ((real sub).raw_active pm pq room sparse X)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.raw_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,cut,raw_empty (hh := hh) (S := S) pq X p hit z,sub_zero] using
    le z (w.win z) (w.pos z)

include pm pq room sparse in
theorem raw_transfer (pb : PolyBound bits) (rest : RawRest hh S C.bad)
    (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (missed C.bad)) z (clipped q z k)) := by
  rw [← excluded pq C]
  exact Transfer.raw_transfer pm pq pr pb _ (raw_pass pm pq room sparse rest) fast

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
