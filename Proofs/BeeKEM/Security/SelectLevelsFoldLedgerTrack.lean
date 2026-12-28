module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLedgerApprox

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

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

namespace Coverage

open ByRequest (uncovered uncovered_iff)
open Survives.Position (slice)
open Phase (windowEntry_hit)

theorem compare {x y w : ℝ} {c b : ℝ≥0∞} (first : ENNReal.ofReal |x - y| ≤ c)
    (second : ENNReal.ofReal |y - w| ≤ b) : ENNReal.ofReal |x - w| ≤ b + c := by
  rw [add_comm]
  apply le_trans _ (add_le_add first second)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le x y w)

def Tracks (W : Law m) (p : PublicEvent m) (G : Condition m q → Prop) :=
  ∀ a : Nat, ∃ D, G D ∧ Accuracy a (mass q W (mismatch (excluded D) p))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (pb : PolyBound bits)
include pm pq pr pb

theorem flex_tracks (ready : FlexFast T)
    (good : Tracks (q := q) (Many.flexWeights hh S T) p (FlexPass hh S)) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T p z (clipped q z k)) := by
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨D,pass,small⟩ := good a
  obtain ⟨ε,low,le⟩ := Transfer.flex_transfer pm pq pr pb D pass ready
  exact ⟨_,fun z _ ↦ ε z,small,⟨ε,low,fun _ _ _ ↦ le_rfl⟩,
    fun z k pos ↦ compare (le z k pos) (flex_change T (excluded D) p z (clipped q z k))⟩

theorem raw_tracks (ready : RawFast q A)
    (good : Tracks (q := q) (Many.rawWeights hh S A q) p (RawPass hh S)) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q p z (clipped q z k)) := by
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨D,pass,small⟩ := good a
  obtain ⟨ε,low,le⟩ := Transfer.raw_transfer pm pq pr pb D pass ready
  exact ⟨_,fun z _ ↦ ε z,small,⟨ε,low,fun _ _ _ ↦ le_rfl⟩,
    fun z k pos ↦ compare (le z k pos) (raw_change A (excluded D) p z (clipped q z k))⟩

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
