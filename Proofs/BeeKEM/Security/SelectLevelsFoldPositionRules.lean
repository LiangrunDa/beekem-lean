module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionPass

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

def absent (B : Policies.Rules m q) : Test m q := fun z k _ ↦ OriginalBudget.missing B z k

def rules (pm : PolyBound m) (pq : PolyBound q) (B : Policies.Rules m q) : Check m q where
  bad := absent B
  run z k _ := (OriginalBudget.passes pm pq B).run z k
  eval z k _ t := by
    simp only [OriginalBudget.passes,Adaptive.table_value,Native.checked,Native.All,
      absent,OriginalBudget.missing,not_and,not_not]
  cheap := by
    obtain ⟨u,pu,fee⟩ := (OriginalBudget.passes pm pq B).cheap
    exact ⟨_,pu,fun z k pos _ ↦ fee z k pos⟩

theorem same_single (B : Policies.Rules m q) (d : Target.Selectors m q) :
    RealIff q (B.missed d) (single (absent B) d) :=
  OriginalBudget.same B d

def uncovered (B : Policies.Rules m q) : Many.Test m q := missed (absent B)

theorem uncovered_iff (B : Policies.Rules m q) (i : Slot (q z)) (t : Transcript (User (m z))) :
    uncovered B z k i t ↔ ∃ p : Slot (q z), Screen.Marked i.val (record p.val t) ∧
      Native.present (height q z) i t ∧
      ¬ ∃ a, Covers ((B.entry z k a).atLog (record p.val t)) (Varying.positive q z) k i t := by
  refine exists_congr fun p ↦ ?_
  have sim := Survives.Position.follows p.val t
  have x : OperationTrace.Same t (record p.val t) := ⟨rfl,Phase.events sim.edits⟩
  simp only [absent,OriginalBudget.missing,Native.present,Covers,x.least (Varying.positive q z),
    x.required (Varying.positive q z),Phase.outsideWallet_iff sim.edits]

theorem closed (keep : OriginalBudget.Closed B) {i : Slot (q z)} {t : Transcript (User (m z))}
    (yes : uncovered B z k i t) : OriginalBudget.missing B z k i t := by
  obtain ⟨p,_,ok,no⟩ := (uncovered_iff B i t).mp yes
  refine ⟨ok,?_⟩
  rintro ⟨a,good⟩
  obtain ⟨b,eq⟩ := keep z k (Survives.Position.follows p.val t) a
  exact no ⟨b,eq.symm ▸ good⟩

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
