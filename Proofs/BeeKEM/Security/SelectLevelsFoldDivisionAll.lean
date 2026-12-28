module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionOptions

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_value first_steps)
open Survives (Property)
open Survives.Focus (atSlot)

namespace Options

variable (F : Options m q)

theorem probe_cost (pq : PolyBound q) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ i t,
      t.log.length ≤ q z+1 → ViewBound t.log (q z+1) → (F.probe z k i t).steps ≤ p z := by
  obtain ⟨r,pr,fee⟩ := F.cheap
  have log := scan_poly (pq.add (PolyBound.const 1)) (PolyBound.const 8)
  refine ⟨_,((log.add ((PolyBound.const 4).mul F.poly)).add (scan_poly F.poly pr)).add
    (PolyBound.const 5),?_⟩
  intro z k pos i t len views
  apply Nat.add_le_add_right _ 5
  refine Nat.add_le_add (Nat.add_le_add_right (Cost.scan_mono len le_rfl) _) ?_
  exact Wide.Select.Meter.first_steps List.length_finRange.le fun a _ ↦
    fee z k pos a _ ((Survives.Focus.length i t).trans_le len) (Survives.Focus.views i views)

def groups (pq : PolyBound q) : Grouping m q where
  size := F.size
  poly := F.poly
  part := F.label
  code z k := ⟨fun i t ↦ ⟨F.label z k i t,(F.probe z k i t).steps + 1⟩,fun _ _ ↦ rfl⟩
  time := by
    obtain ⟨p,pp,fee⟩ := F.probe_cost pq
    exact ⟨_,pp.add (PolyBound.const 1),fun z k pos i t len views ↦
      Nat.add_le_add_right (fee z k pos i t len views) 1⟩

def All (z k : Nat) (t : Transcript (User (m z))) :=
  ∀ i : Slot (q z), ∃ a, (F.rule z k a).holds (atSlot i t)

def condition (pq : PolyBound q) : Condition m q where
  rule z k := ⟨F.All z k,by
    intro t r sim yes i
    obtain ⟨a,ok⟩ := yes i
    exact ⟨a,(F.rule z k a).moves (Survives.Focus.monotone i sim) ok⟩⟩
  test := ⟨fun z k t ↦ Cost.every (List.finRange (q z+1)) fun i ↦
    let y := F.probe z k i t
    ⟨y.value.isSome,y.steps+2⟩,by
      obtain ⟨p,pp,fee⟩ := F.probe_cost pq
      refine ⟨_,scan_poly (pq.add (PolyBound.const 1)) (pp.add (PolyBound.const 2)),?_⟩
      intro z k pos t len views
      exact Cost.every_steps List.length_finRange.le fun i _ ↦
        Nat.add_le_add_right (fee z k pos i t len views) 2⟩
  eval z k t := by
    simp only [Cost.every_true,List.mem_finRange,forall_const,probe_iff,All]

def division (pq : PolyBound q) : Division (F.condition pq) where
  groups := F.groups pq
  part j := F.useOne j
  sound := by
    intro j d z k _ _ t atLog ok found
    have yes := F.found (ok (d z).2.2.1)
    change F.label z k (d z).2.2.1 t = j z at found
    rw [Survives.Focus.fixed atLog,found] at yes
    exact yes

end Options

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
