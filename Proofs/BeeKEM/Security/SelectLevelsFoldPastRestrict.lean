module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPastCommon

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

open Cutoff (vote)
open Output (Sub)
open Pinned (selectFlex selectRaw)

theorem meet_left (u v : Many.Test m q) : Sub (meet u v) u :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1⟩

theorem meet_right (u v : Many.Test m q) : Sub (meet u v) v :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.2⟩

variable (pb : PolyBound bits)
include pm pq pb

theorem FlexPass.test_meet (pass : FlexPass hh S D) (inc : Includes D v) :
    FlexTarget hh S u ↔ FlexTarget hh S (meet u v) := by
  refine ⟨(meet_left u v).flex pq,?_⟩
  intro test C w yes
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,negl,le⟩ := flex_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  let B := selectFlex pq w (gate D pq) C
  have both : Many.Isolated.FlexYes hh S w (meet u v) B.player :=
    flex_both (C := B) (Output.flex_keep (C := C) pq w yes (gate D pq)) (flex_yes pq inc w C.player)
  refine (negl.add (test B w both)).mono fun z ↦ ?_
  have diff := Cutoff.plus (le z (w.win z) (w.pos z))
  have cap : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,B,selectFlex,cap,yes.rate,flex_bit (hh := hh) (S := S) pq inc] using diff

theorem RawPass.test_meet (pass : RawPass hh S D) (inc : Includes D v) :
    RawTarget hh S u ↔ RawTarget hh S (meet u v) := by
  refine ⟨(meet_left u v).raw pq,?_⟩
  intro test C w yes
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,negl,le⟩ := raw_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  let B := selectRaw pq w (gate D pq) C
  have both : Many.Isolated.RawYes hh S w (meet u v) B.player :=
    raw_both (C := B) (Output.raw_keep (C := C) pq w yes (gate D pq)) (raw_yes pq inc w C.player)
  refine (negl.add (test B w both)).mono fun z ↦ ?_
  have diff := Cutoff.plus (le z (w.win z) (w.pos z))
  have cap : clipped q z (w.win z) = w.win z := min_eq_left (w.cap z)
  simpa only [magnitude,B,selectRaw,cap,yes.rate,raw_bit (hh := hh) (S := S) pq inc] using diff

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
