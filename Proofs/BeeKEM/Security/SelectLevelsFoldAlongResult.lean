module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAlongIff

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pr

theorem FlexAlong.uniform (all : FlexAlong hh S u) (ready : FlexFast T)
    (good : ∀ s, FlexLate hh S u s T) : UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨s,le⟩ := Reads.peak q (flexKI S hh T)
  refine ⟨_,all pr T ready s (good s),fun z k pos ↦ ?_⟩
  refine le_trans ?_ (le z k pos)
  rw [Phase.Private.flex_eq,magnitude,Disclosure.flex_capped (q := q) hh S T z k]
  exact le_rfl

include pm pq ph room small in
theorem FlexAlong.secure (all : FlexAlong hh S u) (ready : FlexFast T)
    (good : ∀ s, FlexLate hh S u s T) : FlexSecure hh S T :=
  flex_finish pm pq room ph small (all.uniform pr ready good)

theorem RawAlong.uniform (all : RawAlong hh S u) (ready : RawFast q A)
    (good : ∀ s, RawLate hh S u s A) : UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨s,le⟩ := Reads.peak q (rawKI S hh A q)
  refine ⟨_,all pr A ready s (good s),fun z k pos ↦ ?_⟩
  refine le_trans ?_ (le z k pos)
  rw [Phase.Private.raw_eq,magnitude,Disclosure.raw_capped (q := q) hh S A z k]
  exact le_rfl

include pm pq ph room small in
theorem RawAlong.secure (all : RawAlong hh S u) (ready : RawFast q A)
    (good : ∀ s, RawLate hh S u s A) : RawSecure hh S A q :=
  raw_finish pm pq room ph small (all.uniform pr ready good)

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
