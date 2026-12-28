module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionRules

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

include room ok

theorem flex_rules (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S)) :
    Transfer.FlexPass hh S (condition pq (rules pm pq B)) := by
  obtain ⟨sparse,checked⟩ := Folded.Threshold.checked ok.bits sec
  exact flex_pass pm pq room sparse (fun X ↦
    ⟨_,fun z k pos cap t run ↦ ((same_single B X.d) z k pos cap t run).mp,
      B.flex_close pm pq room ok X sparse (checked X)⟩)

theorem flex_difference (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S))
    (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (uncovered B)) z (clipped q z k)) := by
  have eq : Transfer.excluded (condition pq (rules pm pq B)) = Many.someSlot (uncovered B) :=
    excluded pq (rules pm pq B)
  rw [← eq]
  exact Transfer.flex_transfer pm pq pr ok.bits _ (flex_rules pm pq room ok sec) fast

theorem flex_iff (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S))
    (pr : PolyBound r) (fast : FlexFast T) :
    UniformSmall (flexKI S hh T) ↔
      WindowSmall q (Many.flexGap hh S T (Many.someSlot (uncovered B))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq := flex_difference (hh := hh) pm pq room ok sec pr fast
  rw [Phase.Private.flex_eq,eq.iff_small,window_iff]

theorem raw_rules (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J)) :
    Transfer.RawPass hh S (condition pq (rules pm pq B)) := by
  obtain ⟨sparse,checked⟩ := Folded.Threshold.checked ok.bits sec
  exact raw_pass pm pq room sparse (fun X ↦
    ⟨_,fun z k pos cap t run ↦ ((same_single B X.d) z k pos cap t run).mp,
      B.raw_close pm pq room ok X sparse (checked X) (out X)⟩)

theorem raw_difference (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J))
    (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (uncovered B)) z (clipped q z k)) := by
  have eq : Transfer.excluded (condition pq (rules pm pq B)) = Many.someSlot (uncovered B) :=
    excluded pq (rules pm pq B)
  rw [← eq]
  exact Transfer.raw_transfer pm pq pr ok.bits _ (raw_rules pm pq room ok sec out) fast

theorem raw_iff (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J))
    (pr : PolyBound r) (fast : RawFast q A) :
    UniformSmall (rawKI S hh A q) ↔
      WindowSmall q (Many.rawGap hh S A q (Many.someSlot (uncovered B))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq := raw_difference (hh := hh) pm pq room ok sec out pr fast
  rw [Phase.Private.raw_eq,eq.iff_small,window_iff]

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
