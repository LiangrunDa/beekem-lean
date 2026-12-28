module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferSplit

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)
include pm pq pr

theorem flex_transfer (pb : PolyBound bits) (D : Condition m q)
    (pass : ∀ (C : FlexCase P bits m q) (s : Schedule q), FlexFixed D s C.player →
      Negligible (fun z ↦ flexKI S hh C.player z (s.win z)))
    (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (excluded D) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.flexGap hh S T (included D)))
  obtain ⟨C,hold,le⟩ := flex_target S hh pb pm pq pr
    (FinalTests.flex_fast pq fast D.test w.pos) (flex_safe D w T)
  refine ⟨_,(pass C w hold).mul_poly (Target.factor_poly pm pq),fun z k hk ↦ ?_⟩
  specialize le z
  rw [Phase.Private.flex_eq,magnitude,flex_included] at le
  rw [magnitude,Disclosure.flex_capped (q := q) hh S T z k,flex_split hh S D,add_sub_cancel_left]
  exact (high z k hk).trans le

theorem raw_transfer (pb : PolyBound bits) (D : Condition m q)
    (pass : ∀ (C : RawCase P bits m q) (s : Schedule q), RawFixed D s C.player →
      Negligible (fun z ↦ rawKI S hh C.player q z (s.win z)))
    (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (excluded D) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.rawGap hh S A q (included D)))
  obtain ⟨C,hold,le⟩ := raw_target S hh pb pm pq pr
    (FinalTests.raw_fast pq fast D.test w.pos) (raw_safe D w A)
  refine ⟨_,(pass C w hold).mul_poly (Target.factor_poly pm pq),fun z k hk ↦ ?_⟩
  specialize le z
  rw [Phase.Private.raw_eq,magnitude,raw_included] at le
  rw [magnitude,Disclosure.raw_capped (q := q) hh S A z k,raw_split hh S D,add_sub_cancel_left]
  exact (high z k hk).trans le

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
