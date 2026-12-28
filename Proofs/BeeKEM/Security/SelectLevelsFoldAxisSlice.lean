module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberResult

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

namespace Output

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

variable {w : Schedule q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pq

theorem flex_slice (p : Nat → Prop) [DecidablePred p] (test : FlexTarget hh S (active u p))
    {C : FlexCase P bits m q} (yes : Many.Isolated.FlexYes hh S w u C.player) :
    Negligible fun z ↦ if p z then flexGap hh S C w z else 0 := by
  let f := fun z ↦ decide (p z)
  let B := selectFlex pq w (switch m q f) C
  have kept : Many.Isolated.FlexYes hh S w (active u p) B.player :=
    flex_select (C := C) pq w yes (switch m q f) (fun _ _ on ↦ of_decide_eq_true on)
  refine (test B w kept).mono fun z ↦ ?_
  change _ ≤ flexGap hh S B w z
  split
  · rename_i on
    rw [flex_eq (C := C) yes,flex_eq (C := B) kept]
    exact (flex_on (hh := hh) (S := S) pq C w (show f z = true from decide_eq_true on)).symm.le
  exact zero_le

theorem flex_partition (p : Nat → Prop)
    (left : FlexTarget hh S (active u p)) (right : FlexTarget hh S (active u (fun z ↦ ¬ p z))) :
    FlexTarget hh S u := by
  classical
  intro C w yes
  have l := flex_slice pq p left (C := C) yes
  have r := flex_slice pq _ right (C := C) yes
  refine (l.add r).mono fun z ↦ ?_
  change flexGap hh S C w z ≤ _
  by_cases on : p z <;> simp [on]

theorem raw_slice (p : Nat → Prop) [DecidablePred p] (test : RawTarget hh S (active u p))
    {C : RawCase P bits m q} (yes : Many.Isolated.RawYes hh S w u C.player) :
    Negligible fun z ↦ if p z then rawGap hh S C w z else 0 := by
  let f := fun z ↦ decide (p z)
  let B := selectRaw pq w (switch m q f) C
  have kept : Many.Isolated.RawYes hh S w (active u p) B.player :=
    raw_select (C := C) pq w yes (switch m q f) (fun _ _ on ↦ of_decide_eq_true on)
  refine (test B w kept).mono fun z ↦ ?_
  change _ ≤ rawGap hh S B w z
  split
  · rename_i on
    rw [raw_eq (C := C) yes,raw_eq (C := B) kept]
    exact (raw_on (hh := hh) (S := S) pq C w (show f z = true from decide_eq_true on)).symm.le
  exact zero_le

theorem raw_partition (p : Nat → Prop)
    (left : RawTarget hh S (active u p)) (right : RawTarget hh S (active u (fun z ↦ ¬ p z))) :
    RawTarget hh S u := by
  classical
  intro C w yes
  have l := raw_slice pq p left (C := C) yes
  have r := raw_slice pq _ right (C := C) yes
  refine (l.add r).mono fun z ↦ ?_
  change rawGap hh S C w z ≤ _
  by_cases on : p z <;> simp [on]

end Output

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
