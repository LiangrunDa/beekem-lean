module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreGap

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq room

section
variable (one : Immediate.FlexCheck S m (expanded m q))
    (T : FlexCase P bits m q)
include one

theorem Split.flex_small (B : Split T.d) :
    WindowSmall q (flexEvent hh S T (event B.accept)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← window_iff]
  obtain ⟨w,r,high⟩ := B.peak_cell (flexScore hh S T) (flex_additive hh S T)
  let p : Flags m := fun z ↦ B.table z (r z)
  let u := Pinned.cell T.d B.G B.accept r
  have tiny := one (Immediate.tagged S.fill w p (tests w u) T.player)
    (Immediate.flex_fast _ _ _ _ pm pq (paid w u) T.fast) (Immediate.flex_fixed _ _ _ _)
  have pass : Negligible (fun z ↦ magnitude (flexEvent hh S T (event u)) z (w.win z)) := by
    refine tiny.mono fun z ↦ ?_
    rw [Phase.Private.flex_eq,magnitude,magnitude,flex_selected (hh := hh) room w T (B.guarded r) z]
  exact ⟨_,pass.mul_poly B.G.poly,high⟩

theorem Library.flex_close (D : Library m q) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (D.missed T.d) z (clipped q z k)) := by
  have low := (D.split T.d pm pq).flex_small (hh := hh) pm pq room one T
  rw [D.selected] at low
  refine ((window_iff _ _).mpr low).mono fun z k _ ↦ ?_
  simp only [magnitude,D.flex_split,add_sub_cancel_left,le_refl]

theorem Library.flex_iff (D : Library m q) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (D.missed T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(D.flex_close pm pq room one T).iff_small,window_iff]

end

section
variable (one : Immediate.RawCheck S m (expanded m q))
    (A : RawCase P bits m q)
include one

theorem Split.raw_small (B : Split A.d) :
    WindowSmall q (rawEvent hh S A (event B.accept)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← window_iff]
  obtain ⟨w,r,high⟩ := B.peak_cell (rawScore hh S A) (raw_additive hh S A)
  let p : Flags m := fun z ↦ B.table z (r z)
  let u := Pinned.cell A.d B.G B.accept r
  have tiny := one (Immediate.original S.fill w p (tests w u) A.player)
    (Immediate.raw_fast _ _ _ _ pm pq (paid w u) A.fast) (Immediate.raw_fixed _ _ _ _)
  have pass : Negligible (fun z ↦ magnitude (rawEvent hh S A (event u)) z (w.win z)) := by
    refine tiny.mono fun z ↦ ?_
    rw [Phase.Private.raw_eq,magnitude,magnitude,raw_selected (hh := hh) room w A (B.guarded r) z]
  exact ⟨_,pass.mul_poly B.G.poly,high⟩

theorem Library.raw_close (D : Library m q) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (D.missed A.d) z (clipped q z k)) := by
  have low := (D.split A.d pm pq).raw_small (hh := hh) pm pq room one A
  rw [D.selected] at low
  refine ((window_iff _ _).mpr low).mono fun z k _ ↦ ?_
  simp only [magnitude,D.raw_split,add_sub_cancel_left,le_refl]

theorem Library.raw_iff (D : Library m q) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (D.missed A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(D.raw_close pm pq room one A).iff_small,window_iff]

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
