module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBiasScore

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_close (ready : FlexFast T) (low : Controlled (Many.flexWeights hh S T) q) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (conflict m q) z (clipped q z k)) := by
  have real := flex_actual (hh := hh) (S := S) T
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨d,few⟩ := (controlled_price real).mp low a
  have almost := flex_outside (hh := hh) pm pq room ok pr sec
    (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩ ready
  obtain ⟨ε,small,le⟩ := almost
  refine ⟨_,fun z _ ↦ ε z,few,⟨ε,small,fun _ _ _ ↦ le_rfl⟩,fun z k pos ↦ ?_⟩
  rw [add_comm _ (ε z)]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  rw [power,← mass_eq real _ pos]
  exact Many.flex_le hh S T (excess m q (fun z ↦ z^d)) z (clipped q z k)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_close (ready : RawFast q A) (low : Controlled (Many.rawWeights hh S A q) q) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (conflict m q) z (clipped q z k)) := by
  have real := raw_actual (hh := hh) (S := S) A (q := q)
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨d,few⟩ := (controlled_price real).mp low a
  have almost := raw_outside (hh := hh) pm pq room ok pr sec out
    (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩ ready
  obtain ⟨ε,small,le⟩ := almost
  refine ⟨_,fun z _ ↦ ε z,few,⟨ε,small,fun _ _ _ ↦ le_rfl⟩,fun z k pos ↦ ?_⟩
  rw [add_comm _ (ε z)]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  rw [power,← mass_eq real _ pos]
  exact Many.raw_le hh S A q (excess m q (fun z ↦ z^d)) z (clipped q z k)

end

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
