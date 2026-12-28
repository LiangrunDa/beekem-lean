module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeBit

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

open Cutoff (vote)
variable {u : Many.Test m q}

theorem flex_windows (cover : Includes D u)
    (close : Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (excluded D) z (clipped q z k))) :
    ∃ (w : Schedule q) (ε : Nat → ℝ≥0∞), Negligible ε ∧
      Many.Isolated.FlexYes hh S w u (FinalTests.tagged (gate D pq) w.win T) ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z +
        magnitude (Many.flexGap hh S (FinalTests.tagged (gate D pq) w.win T) (vote m)) z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := close
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.flexGap hh S T (excluded D)))
  refine ⟨w,ε,small,flex_yes pq cover w T,fun z k pos ↦ ?_⟩
  rw [Phase.Private.flex_eq]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  simp only [magnitude,flex_bit (hh := hh) (S := S) pq cover]
  exact high z k pos

theorem raw_windows (cover : Includes D u)
    (close : Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (excluded D) z (clipped q z k))) :
    ∃ (w : Schedule q) (ε : Nat → ℝ≥0∞), Negligible ε ∧
      Many.Isolated.RawYes hh S w u (FinalTests.original (gate D pq) w.win A) ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z +
        magnitude (Many.rawGap hh S (FinalTests.original (gate D pq) w.win A) q (vote m)) z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := close
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.rawGap hh S A q (excluded D)))
  refine ⟨w,ε,small,raw_yes pq cover w A,fun z k pos ↦ ?_⟩
  rw [Phase.Private.raw_eq]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  simp only [magnitude,raw_bit (hh := hh) (S := S) pq cover]
  exact high z k pos

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
