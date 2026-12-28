module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionPick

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (norm)

namespace OnePolicy

variable (pm : PolyBound m) (pq : PolyBound q)

theorem assigned {d : Target.Selectors m q} {a : Choice B} {t : Transcript (User (m z))}
    (one : Target.At (d z) 0 t.log) (ok : whole (absent B) z k t)
    (chosen : Spot.label d (groups pm pq B) z k t = a z) :
    whole (absent (pick B pq a).menu) z k t := by
  intro p i hit bad
  have orig := ok p i hit
  obtain ⟨_,slot,eq⟩ := Survives.Position.coordinates one hit
  rw [eq] at bad orig
  have selected : (classify B z k i t).value = a z := by
    rw [slot]
    exact chosen
  obtain ⟨present,no⟩ := bad
  have good : ∃ b, Covers ((B.entry z k b).atLog (norm t)) (Varying.positive q z) k i (norm t) :=
    Classical.byContradiction fun miss ↦ orig ⟨present,miss⟩
  exact no ⟨(0 : Fin 1),success pq selected present good⟩

def division (B : Policies.Rules m q) :
    Transfer.Division (condition pq (rules pm pq B)) where
  groups := groups pm pq B
  part a := condition pq (rules pm pq (pick B pq a).menu)
  sound a d z k _ _ t one ok chosen := assigned pm pq (a := a) (d := d) (z := z) (k := k) (t := t) one ok chosen

end OnePolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
