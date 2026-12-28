module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeEmpty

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

namespace OriginalBudget

open Phase.Private.Window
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

include room ok

theorem flex_covered (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S)) (closed : Closed B)
    (C : FlexCase P bits m q) (w : Schedule q)
    (hit : Transfer.FlexFixed (checkAll pm pq closed) w C.player) :
    Negligible (fun z ↦ flexKI S hh C.player z (w.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,pass⟩ := Folded.Threshold.checked ok.bits sec
  have main := B.flex_close pm pq (hh := hh) room ok C sparse (pass C)
  obtain ⟨ε,small,le⟩ := close_trans main ((same B C.d).flex_active pm pq room sparse C)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.flex_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,cut,flex_empty (hh := hh) (S := S) pm pq C hit z,sub_zero] using
    le z (w.win z) (w.pos z)

theorem flex_close (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S)) (closed : Closed B) (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T) (fun z k ↦ Many.flexGap hh S T (Many.someSlot (missing B)) z (clipped q z k)) := by
  rw [← excluded pm pq closed]
  exact Transfer.flex_transfer pm pq pr ok.bits (checkAll pm pq closed)
    (flex_covered pm pq room ok sec closed) fast

theorem raw_covered (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J)) (closed : Closed B)
    (C : RawCase P bits m q) (w : Schedule q)
    (hit : Transfer.RawFixed (checkAll pm pq closed) w C.player) :
    Negligible (fun z ↦ rawKI S hh C.player q z (w.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,pass⟩ := Folded.Threshold.checked ok.bits sec
  have main := B.raw_close pm pq (hh := hh) room ok C sparse (pass C) (out C)
  obtain ⟨ε,small,le⟩ := close_trans main ((same B C.d).raw_active pm pq room sparse C)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.raw_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,cut,raw_empty (hh := hh) (S := S) pm pq C hit z,sub_zero] using
    le z (w.win z) (w.pos z)

theorem raw_close (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J)) (closed : Closed B) (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A) (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (missing B)) z (clipped q z k)) := by
  rw [← excluded pm pq closed]
  exact Transfer.raw_transfer pm pq pr ok.bits (checkAll pm pq closed)
    (raw_covered pm pq room ok sec out closed) fast

end OriginalBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
