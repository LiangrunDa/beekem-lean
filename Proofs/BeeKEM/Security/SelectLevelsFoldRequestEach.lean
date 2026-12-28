module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestAgain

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

def each (pq : PolyBound q) (D : Condition m q) : Condition m q where
  rule z k := ⟨fun t ↦ ∀ p : Slot (q z), (D.rule z k).holds (record p.val t),
    fun sim yes p ↦ (D.rule z k).moves (Survives.Position.monotone _ sim) (yes p)⟩
  test := ⟨fun z k t ↦ Cost.every (List.finRange (q z+1)) fun p ↦
    let a := D.test.run z k (record p.val t)
    ⟨a.value,scanBound t.log.length 8 + a.steps + 6⟩,by
      obtain ⟨u,pu,fee⟩ := D.test.cheap
      let n := pq.add (PolyBound.const 1)
      refine ⟨_,scan_poly n (((scan_poly n (PolyBound.const 8)).add pu).add (PolyBound.const 6)),?_⟩
      intro z k pos t len views
      exact Cost.every_steps List.length_finRange.le fun p _ ↦ Nat.add_le_add_right
        (Nat.add_le_add (Cost.scan_mono len le_rfl)
          (fee z k pos _ ((Survives.Position.length p.val t).trans_le len)
            (Survives.Position.views _ views))) 6⟩
  eval z k t := by
    simp only [Cost.every_true,List.mem_finRange,forall_const,D.eval]

def perRequest (u : Many.Test m q) : Many.Test m q := fun z k i t ↦
  ∃ p : Slot (q z), Screen.Marked i.val (record p.val t) ∧ u z k i (record p.val t)

theorem Includes.each (pq : PolyBound q) (inc : Includes D u) :
    Includes (Transfer.each pq D) (perRequest u) := by
  rintro z k pos cap t log ⟨hit,no⟩
  change ¬ ∀ p : Slot (q z), (D.rule z k).holds (record p.val t) at no
  obtain ⟨p,bad⟩ := not_forall.mp no
  have sim := Survives.Position.follows p.val t
  obtain ⟨i,yes,miss⟩ := inc pos cap (Phase.actual_of_weakens sim.edits log)
    ⟨⟨Phase.weaken sim.edits hit.1,rfl⟩,bad⟩
  exact ⟨i,⟨hit,sim.asked _ yes.2⟩,p,yes.2,miss⟩

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
