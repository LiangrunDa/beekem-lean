module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRest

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Many (flexGap rawGap)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S)

def FlexRest (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Condition m q) :=
  ∀ C : FlexCase P bits m q, ∃ p, Restricted D p ∧
    Residual.Close (totalFlex hh S C.player)
      (fun z k ↦ flexEvent hh S C p z (clipped q z k))

include pm pq room sparse in
theorem flex_covered (all : FlexRest hh S D) (C : FlexCase P bits m q) (w : Schedule q)
    (hit : FlexFixed D w C.player) :
    Negligible (fun z ↦ flexKI S hh C.player z (w.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨p,sub,main⟩ := all C
  obtain ⟨ε,small,le⟩ := close_trans main (sub.real.flex_active pm pq room sparse C)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.flex_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,cut,flex_empty (hh := hh) (S := S) (p := p) C hit z,sub_zero] using
    le z (w.win z) (w.pos z)

include pm pq room sparse in
theorem flex_close (pb : PolyBound bits) (all : FlexRest hh S D) (pr : PolyBound r)
    (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (excluded D) z (clipped q z k)) :=
  flex_transfer pm pq pr pb D (flex_covered pm pq room sparse all) fast

def RawRest (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Condition m q) :=
  ∀ C : RawCase P bits m q, ∃ p, Restricted D p ∧
    Residual.Close (totalRaw m q h hh S C.player)
      (fun z k ↦ rawEvent hh S C p z (clipped q z k))

include pm pq room sparse in
theorem raw_covered (all : RawRest hh S D) (C : RawCase P bits m q) (w : Schedule q)
    (hit : RawFixed D w C.player) :
    Negligible (fun z ↦ rawKI S hh C.player q z (w.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨p,sub,main⟩ := all C
  obtain ⟨ε,small,le⟩ := close_trans main (sub.real.raw_active pm pq room sparse C)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.raw_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,cut,raw_empty (hh := hh) (S := S) (p := p) C hit z,sub_zero] using
    le z (w.win z) (w.pos z)

include pm pq room sparse in
theorem raw_close (pb : PolyBound bits) (all : RawRest hh S D) (pr : PolyBound r)
    (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (excluded D) z (clipped q z k)) :=
  raw_transfer pm pq pr pb D (raw_covered pm pq room sparse all) fast

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
