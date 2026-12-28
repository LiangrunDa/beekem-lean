module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionCoordinates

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

abbrev Choice (B : Policies.Rules m q) := ∀ z, Fin (B.size z+1)

def pick (B : Policies.Rules m q) (pq : PolyBound q) (a : Choice B) : Reach.Solo m q :=
  Reach.extract B pq fun z _ ↦ finSuccEquiv (B.size z) (a z)

def classify (B : Policies.Rules m q) (z k : Nat) (i : Slot (q z))
    (t : Transcript (User (m z))) : Tick (Fin (B.size z+1)) :=
  let u := norm t
  let data := Adaptive.table (B.entry z k) u (B.read z k)
  let pos := Fold.find (Varying.positive q z) k i u data.value
  ⟨(finSuccEquiv (B.size z)).symm pos.value,data.steps + pos.steps + 7⟩

def groups (pm : PolyBound m) (pq : PolyBound q) (B : Policies.Rules m q) : Grouping m q where
  size z := B.size z + 1
  poly := B.poly.add (PolyBound.const 1)
  part z k i t := (classify B z k i t).value
  code z k := ⟨classify B z k,fun _ _ ↦ rfl⟩
  time := by
    obtain ⟨u,pu,fee⟩ := B.fee
    have slot := (pu.add ((pm.add pq).add (PolyBound.const 6))).add (PolyBound.const 3)
    have tab := (B.poly.mul slot).add (PolyBound.const 2)
    have sel := Fold.find_poly pm pq (poly_height pq) B.poly
    refine ⟨_,(tab.add sel).add (PolyBound.const 7),?_⟩
    intro z k pos i t len views
    apply Nat.add_le_add_right _ 7
    exact Nat.add_le_add (Cost.Path.table_steps fun j ↦
      Nat.add_le_add_right (fee z k pos j (norm t) len views) _)
      (Fold.find_steps _ _ _ (norm t) _ len views)

theorem success (pq : PolyBound q) {a : Choice B} {i : Slot (q z)}
    {t : Transcript (User (m z))} (chosen : (classify B z k i t).value = a z)
    (present : Native.present (height q z) i (norm t))
    (good : ∃ b, Covers ((B.entry z k b).atLog (norm t)) (Varying.positive q z) k i (norm t)) :
    Covers (((pick B pq a).atWindow z k).policy.atLog (norm t)) (Varying.positive q z) k i
      (norm t) := by
  let masks := Adaptive.tableAt (B.entry z k) (norm t)
  obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp
    ((Native.search (k := k) masks (Varying.positive q z) present).mpr good)
  have selected : finSuccEquiv (B.size z) (a z) = some b := by
    rw [← chosen]
    simp only [classify,Adaptive.table_value,Equiv.apply_symm_apply]
    exact eq
  simp only [pick,Reach.extract,selected,Reach.lookup]
  rw [Fold.find_value] at eq
  have yes := List.find?_some eq
  exact (Native.probe (k := k) (masks b) _ present).mp yes

end OnePolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
