module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticLoss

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

open Attention (Law)

def OnSchedule (W : Law m) (s : Schedule q) (D : Condition m q) (a : Nat) :=
  Accuracy a (fun z _ ↦ (W z (s.win z)).value (excluded D z (s.win z)))

variable (pb : PolyBound bits)
include pm pq pb

theorem flex_approximate
    (select : ∀ (C : FlexCase P bits m q) (w : Schedule q), FlexFixed E w C.player →
      ∀ a, ∃ D : Condition m q, FlexPass hh S D ∧ OnSchedule (Many.flexWeights hh S C.player) w D a) :
    FlexPass hh S E := by
  intro C w hit
  suffices ok : UniformSmall (fun z _ ↦ flexKI S hh C.player z (w.win z)) from
    ok.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨D,pass,low⟩ := select C w hit a
  obtain ⟨ε,small,le⟩ := pass.loss pm pq pb (PolyBound.const 0) C.fast
  refine ⟨_,fun z _ ↦ ε z,low,⟨ε,small,fun _ _ _ ↦ le_rfl⟩,fun z _ _ ↦ ?_⟩
  exact (le z _ (w.pos z) (w.cap z)).trans_eq (add_comm ..)

theorem raw_approximate
    (select : ∀ (C : RawCase P bits m q) (w : Schedule q), RawFixed E w C.player →
      ∀ a, ∃ D : Condition m q, RawPass hh S D ∧ OnSchedule (Many.rawWeights hh S C.player q) w D a) :
    RawPass hh S E := by
  intro C w hit
  suffices ok : UniformSmall (fun z _ ↦ rawKI S hh C.player q z (w.win z)) from
    ok.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨D,pass,low⟩ := select C w hit a
  obtain ⟨ε,small,le⟩ := pass.loss pm pq pb (PolyBound.const 0) C.fast
  refine ⟨_,fun z _ ↦ ε z,low,⟨ε,small,fun _ _ _ ↦ le_rfl⟩,fun z _ _ ↦ ?_⟩
  exact (le z _ (w.pos z) (w.cap z)).trans_eq (add_comm ..)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
