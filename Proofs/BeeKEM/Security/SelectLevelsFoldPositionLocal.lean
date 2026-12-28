module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionAssign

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

open Survives.Position (norm)

namespace OnePolicy

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S)
include room ok sparse

theorem flex_local (Y : Reach.Solo m q) (X : FlexCase P bits m q) (w : Schedule q)
    (hit : Transfer.FlexFixed (condition pq (rules pm pq Y.menu)) w X.player)
    (test : Checks S q (Y.menu.flex (Spot.always m q) pm pq S X)) :
    Negligible (fun z ↦ flexKI S hh X.player z (w.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have main := Y.menu.flex_close (hh := hh) pm pq room ok X sparse test
  have sub : RealSub q (Y.menu.missed X.d) (single (absent Y.menu) X.d) :=
    fun z k pos cap t run ↦ ((same_single Y.menu X.d) z k pos cap t run).mp
  obtain ⟨ε,small,le⟩ := close_trans main ((real sub).flex_active pm pq room sparse X)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.flex_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  have zero := flex_empty (hh := hh) (S := S) pq X (Y.menu.missed X.d) hit z
  change flexEvent hh S X (restricted (Y.menu.missed X.d) (absent Y.menu) X.d) z (w.win z) = 0 at zero
  simpa only [magnitude,cut,zero,sub_zero] using le z (w.win z) (w.pos z)

theorem raw_local (Y : Reach.Solo m q) (X : RawCase P bits m q) (w : Schedule q)
    (hit : Transfer.RawFixed (condition pq (rules pm pq Y.menu)) w X.player)
    (test : Checks S q (Y.menu.raw (Spot.always m q) pm pq S X))
    (out : RandomBits.Unary.Root S.S S.T q S.e (Y.menu.root (Spot.always m q) pm pq S X)) :
    Negligible (fun z ↦ rawKI S hh X.player q z (w.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have main := Y.menu.raw_close (hh := hh) pm pq room ok X sparse test out
  have sub : RealSub q (Y.menu.missed X.d) (single (absent Y.menu) X.d) :=
    fun z k pos cap t run ↦ ((same_single Y.menu X.d) z k pos cap t run).mp
  obtain ⟨ε,small,le⟩ := close_trans main ((real sub).raw_active pm pq room sparse X)
  refine small.mono (fun z ↦ ?_)
  rw [Phase.Private.raw_eq]
  have cut : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  have zero := raw_empty (hh := hh) (S := S) pq X (Y.menu.missed X.d) hit z
  change rawEvent hh S X (restricted (Y.menu.missed X.d) (absent Y.menu) X.d) z (w.win z) = 0 at zero
  simpa only [magnitude,cut,zero,sub_zero] using le z (w.win z) (w.pos z)

end OnePolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
