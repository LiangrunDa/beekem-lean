module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAxisSlice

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

open Output (active Sub)

def Classes.keep (W : Classes v) (u : Many.Test m q) : Classes (meet u v) where
  groups := W.groups
  part j := meet u (W.part j)
  sound := fun j z k pos cap i t log hit yes eq ↦
    ⟨yes.1,W.sound j z k pos cap i t log hit yes.2 eq⟩

theorem Output.Sub.meet (sub : Sub u v) (x : Many.Test m q) :
    Sub (Transfer.meet x u) (Transfer.meet x v) := by
  obtain ⟨N,late⟩ := sub
  exact ⟨N,fun _ _ hz pos cap _ _ run hit yes ↦
    ⟨yes.1,late hz pos cap run hit yes.2⟩⟩

theorem Output.Sub.trans {x : Many.Test m q} (a : Sub u v) (b : Sub v x) : Sub u x := by
  obtain ⟨N,left⟩ := a
  obtain ⟨M,right⟩ := b
  refine ⟨max N M,fun _ _ hz pos cap _ _ run hit yes ↦ ?_⟩
  obtain ⟨hn,hm⟩ := max_le_iff.mp hz
  exact right hm pos cap run hit (left hn pos cap run hit yes)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pq

theorem flex_cut (f : Nat → Nat)
    (low : ∀ b : Nat, FlexTarget hh S (active u (fun z ↦ f z ≤ z^b)))
    (high : ∀ R, Growing R → FlexTarget hh S (active u (fun z ↦ z^(R z) < f z))) :
    FlexTarget hh S u := by
  intro C w yes
  apply ByRequest.Static.Shape.cut (Output.flexGap hh S C w) f
  · exact fun b ↦ Output.flex_slice pq (fun z ↦ f z ≤ z^b) (low b) (C := C) yes
  exact fun R rise ↦ Output.flex_slice pq (fun z ↦ z^(R z) < f z) (high R rise) (C := C) yes

theorem raw_cut (f : Nat → Nat)
    (low : ∀ b : Nat, RawTarget hh S (active u (fun z ↦ f z ≤ z^b)))
    (high : ∀ R, Growing R → RawTarget hh S (active u (fun z ↦ z^(R z) < f z))) :
    RawTarget hh S u := by
  intro C w yes
  apply ByRequest.Static.Shape.cut (Output.rawGap hh S C w) f
  · exact fun b ↦ Output.raw_slice pq (fun z ↦ f z ≤ z^b) (low b) (C := C) yes
  exact fun R rise ↦ Output.raw_slice pq (fun z ↦ z^(R z) < f z) (high R rise) (C := C) yes

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
