module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideClose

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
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

variable (pb : PolyBound bits)
include pm pq room pb

section
variable (one : Immediate.FlexCheck S m (expanded m q))
include one

theorem flex_covered (D : Library m q) (pr : PolyBound r) (fast : FlexFast T) :
    WindowSmall q (flexGap hh S T (included D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,high⟩ := peak q (magnitude (flexGap hh S T (included D)))
  obtain ⟨Y,valid,le⟩ := flex_target S hh pb pm pq pr
    (FinalTests.flex_fast pq fast _ w.pos) (flex_safe D w pm pq T)
  obtain ⟨ε,small,low⟩ := D.flex_close (hh := hh) pm pq room one Y
  rw [← window_iff]
  refine ⟨_,small.mul_poly (Target.factor_poly pm pq),fun z k hk ↦
    (high z k hk).trans ?_⟩
  specialize le z
  rw [Phase.Private.flex_eq,magnitude,flex_included] at le
  refine le.trans (mul_le_mul_right ?_ _)
  specialize low z _ (w.pos z)
  have cap : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  rw [Phase.Private.flex_eq]
  simpa only [magnitude,cap,flex_empty Y valid,sub_zero] using low

theorem flex_check (D : Library m q) (pr : PolyBound r) (fast : FlexFast T) :
    UniformSmall (flexKI S hh T) ↔ WindowSmall q (flexGap hh S T (excluded D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have same : Residual.Close (totalFlex hh S T)
      (fun z k ↦ flexGap hh S T (excluded D) z (clipped q z k)) := by
    refine ((window_iff _ _).mpr (flex_covered (hh := hh) pm pq room pb one D pr fast)).mono
      fun z k _ ↦ ?_
    simp only [magnitude,Disclosure.flex_capped (q := q) hh S T z k,flex_split hh S D,add_sub_cancel_left,le_refl]
  rw [Phase.Private.flex_eq,same.iff_small,window_iff]

end

section
variable (one : Immediate.RawCheck S m (expanded m q))
include one

theorem raw_covered (D : Library m q) (pr : PolyBound r) (fast : RawFast q A) :
    WindowSmall q (rawGap hh S A q (included D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,high⟩ := peak q (magnitude (rawGap hh S A q (included D)))
  obtain ⟨Y,valid,le⟩ := raw_target S hh pb pm pq pr
    (FinalTests.raw_fast pq fast _ w.pos) (raw_safe D w pm pq A)
  obtain ⟨ε,small,low⟩ := D.raw_close (hh := hh) pm pq room one Y
  rw [← window_iff]
  refine ⟨_,small.mul_poly (Target.factor_poly pm pq),fun z k hk ↦
    (high z k hk).trans ?_⟩
  specialize le z
  rw [Phase.Private.raw_eq,magnitude,raw_included] at le
  refine le.trans (mul_le_mul_right ?_ _)
  specialize low z _ (w.pos z)
  have cap : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  rw [Phase.Private.raw_eq]
  simpa only [magnitude,cap,raw_empty Y valid,sub_zero] using low

theorem raw_check (D : Library m q) (pr : PolyBound r) (fast : RawFast q A) :
    UniformSmall (rawKI S hh A q) ↔ WindowSmall q (rawGap hh S A q (excluded D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have same : Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ rawGap hh S A q (excluded D) z (clipped q z k)) := by
    refine ((window_iff _ _).mpr (raw_covered (hh := hh) pm pq room pb one D pr fast)).mono
      fun z k _ ↦ ?_
    simp only [magnitude,Disclosure.raw_capped (q := q) hh S A z k,raw_split hh S D,add_sub_cancel_left,le_refl]
  rw [Phase.Private.raw_eq,same.iff_small,window_iff]

end

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
