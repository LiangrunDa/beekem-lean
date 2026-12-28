module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFirstClash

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

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Conflict

open TracePlan (chosen required)
open Neighborhood (Coord)
open Wide.Select.Meter (first_value first_steps)

variable (pm : PolyBound m) (pq : PolyBound q)

def groups : Grouping m q where
  size z := (m z+1)+(q z+1)
  poly := (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  part z k i t := (scan (m := m) (q := q) z k i t).value.getD 0
  code z k := ⟨fun i t ↦
    let r := scan (m := m) (q := q) z k i t
    ⟨r.value.getD 0,r.steps + 4*((m z+1)+(q z+1)) + 5⟩,fun _ _ ↦ rfl⟩
  time := by
    let n := (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
    let p := ((Cuts.need_poly pm pq (poly_height pq)).add (Cuts.forbid_poly pq)).add
      (PolyBound.const 2)
    refine ⟨_,((scan_poly n p).add ((PolyBound.const 4).mul n)).add (PolyBound.const 5),?_⟩
    intro z k _ i t len views
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply first_steps List.length_finRange.le
    intro a _
    exact Nat.add_le_add_right (Nat.add_le_add
      (Cuts.necessary_steps (Varying.positive q z) i t (address a) len views)
      (Cuts.forbidden_steps k t (address a) len views)) _

def classes : Transfer.Classes (CountTests.denied m q) where
  groups := groups pm pq
  part := first
  sound := by
    intro j z k _ _ i t _ _ no eq
    obtain ⟨a,ok,hit,least⟩ := found no
    change (scan (m := m) (q := q) z k i t).value.getD 0 = j z at eq
    rw [ok,Option.getD_some] at eq
    refine ⟨no.1,?_⟩
    rw [← eq]
    exact ⟨hit,least⟩

end Conflict

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
