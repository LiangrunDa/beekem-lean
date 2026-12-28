module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelative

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

variable (pb : PolyBound bits)
include pm pq pb

theorem FlexPass.on (pass : FlexPass hh S D) (C : FlexCase P bits m q)
    (w : Schedule q) (hit : FlexFixed E w C.player)
    (p : Nat → Prop) [DecidablePred p]
    (sub : ∀ z, p z → ∀ t, (E.rule z (w.win z)).holds t → (D.rule z (w.win z)).holds t) :
    Negligible fun z ↦ if p z then flexKI S hh C.player z (w.win z) else 0 := by
  obtain ⟨_,small,le⟩ := pass.loss pm pq pb (PolyBound.const 0) C.fast
  refine small.mono fun z ↦ ?_
  split
  · rename_i hz
    have zero : (Many.flexWeights hh S C.player z (w.win z)).value
        (excluded D z (w.win z)) = 0 := by
      apply Many.flex_zero
      intro j bit ω t no
      let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
      have good := hit z j.val (Derived.tags ω.1) G (Derived.transform (S.enc z) (S.decode z)) bit ω no.1
      exact no.2 (sub z hz _ ((E.rule z (w.win z)).moves (OriginalBudget.to_visible _) good))
    simpa only [zero,add_zero] using le z _ (w.pos z) (w.cap z)
  exact zero_le

theorem RawPass.on (pass : RawPass hh S D) (C : RawCase P bits m q)
    (w : Schedule q) (hit : RawFixed E w C.player)
    (p : Nat → Prop) [DecidablePred p]
    (sub : ∀ z, p z → ∀ t, (E.rule z (w.win z)).holds t → (D.rule z (w.win z)).holds t) :
    Negligible fun z ↦ if p z then rawKI S hh C.player q z (w.win z) else 0 := by
  obtain ⟨_,small,le⟩ := pass.loss pm pq pb (PolyBound.const 0) C.fast
  refine small.mono fun z ↦ ?_
  split
  · rename_i hz
    have zero : (Many.rawWeights hh S C.player q z (w.win z)).value
        (excluded D z (w.win z)) = 0 := by
      apply Many.raw_zero
      intro j bit ω t no
      let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
      have good := hit z j.val G Data.unchanged bit ω no.1
      exact no.2 (sub z hz _ ((E.rule z (w.win z)).moves (OriginalBudget.to_visible _) good))
    simpa only [zero,add_zero] using le z _ (w.pos z) (w.cap z)
  exact zero_le

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
