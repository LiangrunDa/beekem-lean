module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedTail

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

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Attention (Law mass)

variable (pb : PolyBound bits) (pr : PolyBound r)
include pm pq pb pr

theorem FlexPass.loss (pass : FlexPass hh S D) (fast : FlexFast T) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
      flexKI S hh T z k ≤ ε z + (Many.flexWeights hh S T z k).value (excluded D z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := flex_transfer pm pq pr pb D pass fast
  refine ⟨ε,small,fun z k pos cap ↦ ?_⟩
  have cut : clipped q z k = k := min_eq_left cap
  have low := le z k pos
  simp only [magnitude,cut] at low
  rw [Phase.Private.flex_eq]
  exact (Cutoff.plus low).trans (add_le_add le_rfl (Many.flex_le hh S T (excluded D) z k))

theorem RawPass.loss (pass : RawPass hh S D) (fast : RawFast q A) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
      rawKI S hh A q z k ≤ ε z + (Many.rawWeights hh S A q z k).value (excluded D z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := raw_transfer pm pq pr pb D pass fast
  refine ⟨ε,small,fun z k pos cap ↦ ?_⟩
  have cut : clipped q z k = k := min_eq_left cap
  have low := le z k pos
  simp only [magnitude,cut] at low
  rw [Phase.Private.raw_eq]
  exact (Cutoff.plus low).trans (add_le_add le_rfl (Many.raw_le hh S A q (excluded D) z k))

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
