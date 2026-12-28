module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticGoal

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

variable (pb : PolyBound bits) (ph : PolyBound h) (small : Negligible S.honestError)

def FlexTarget (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ (C : FlexCase P bits m q) (w : Schedule q),
    Many.Isolated.FlexYes hh S w u C.player →
    Negligible fun z ↦ magnitude (Many.flexGap hh S C.player (vote m)) z (w.win z)

theorem flex_necessary (all : Target.FlexTest hh S m q) : FlexTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w yes
  have low := (all C.d C.player C.fast C.before).schedule w.win w.pos
  refine low.mono fun z ↦ ?_
  rw [Phase.Private.flex_eq,magnitude,magnitude,yes.rate]

include pm pq pb in
theorem FlexPass.target (pass : FlexPass hh S D) (inc : Includes D u) :
    Target.FlexTest hh S m q ↔ FlexTarget hh S u := by
  refine ⟨flex_necessary,?_⟩
  intro test d σ T fast one
  let C : FlexCase P bits m q := ⟨σ,d,T,fast,one⟩
  have close := flex_transfer pm pq (PolyBound.const 0) pb D pass fast
  obtain ⟨w,ε,negl,yes,le⟩ := flex_windows pq inc close
  exact ⟨_,negl.add (test (Pinned.selectFlex pq w (gate D pq) C) w yes),le⟩

include pm pq pb room ph small in
theorem FlexPass.full (pass : FlexPass hh S D) (inc : Includes D u) :
    FlexAll hh S m q ↔ FlexTarget hh S u :=
  (Target.flex_all pm pb pq ph room small).trans (pass.target pm pq pb inc)

def RawTarget (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ (C : RawCase P bits m q) (w : Schedule q),
    Many.Isolated.RawYes hh S w u C.player →
    Negligible fun z ↦ magnitude (Many.rawGap hh S C.player q (vote m)) z (w.win z)

theorem raw_necessary (all : Target.RawTest hh S m q) : RawTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w yes
  have low := (all C.d C.player C.fast C.before).schedule w.win w.pos
  refine low.mono fun z ↦ ?_
  rw [Phase.Private.raw_eq,magnitude,magnitude,yes.rate]

include pm pq pb in
theorem RawPass.target (pass : RawPass hh S D) (inc : Includes D u) :
    Target.RawTest hh S m q ↔ RawTarget hh S u := by
  refine ⟨raw_necessary,?_⟩
  intro test d σ A fast one
  let C : RawCase P bits m q := ⟨σ,d,A,fast,one⟩
  have close := raw_transfer pm pq (PolyBound.const 0) pb D pass fast
  obtain ⟨w,ε,negl,yes,le⟩ := raw_windows pq inc close
  exact ⟨_,negl.add (test (Pinned.selectRaw pq w (gate D pq) C) w yes),le⟩

include pm pq pb room ph small in
theorem RawPass.full (pass : RawPass hh S D) (inc : Includes D u) :
    RawAll hh S m q ↔ RawTarget hh S u :=
  (Target.raw_all pm pb pq ph room small).trans (pass.target pm pq pb inc)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
