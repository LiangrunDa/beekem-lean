module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionMeet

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

variable {u : Many.Test m q}

def projected (u : Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ u z k i (atSlot i t)

theorem reports_of (eq : ∀ z k t, ¬ (D.rule z k).holds t ↔
    ∃ i : Slot (q z), Screen.Marked i.val t ∧ u z k i t) : Reports D (projected u) := by
  intro z k i t
  rw [eq]
  constructor
  · rintro ⟨a,mark,no⟩
    obtain ⟨eq,hit⟩ := Survives.Focus.marked.mp mark
    obtain rfl : a = i := Fin.ext eq
    exact ⟨hit,no⟩
  exact fun ⟨hit,no⟩ ↦ ⟨i,Survives.Focus.marked.mpr ⟨rfl,hit⟩,no⟩

variable (pm : PolyBound m) (pq : PolyBound q)

theorem native {B : Policies.Rules m q} (closed : OriginalBudget.Closed B) :
    Reports (OriginalBudget.checkAll pm pq closed) (projected (OriginalBudget.missing B)) := by
  apply reports_of
  intro z k t
  change ¬ Native.All (B.entry z k) (Varying.positive q z) k t ↔ _
  simp only [Native.All,OriginalBudget.missing,not_forall,exists_prop]

theorem counts (F : CountTests.Boards m q) :
    Reports (CountTests.condition pm pq F) (CountTests.failure F) := by
  have eq : projected (CountTests.failure F) = CountTests.failure F := by
    funext z k i t
    have sim := Survives.Focus.follows i t
    have x : OperationTrace.Same t (atSlot i t) := ⟨rfl,Phase.events sim.edits⟩
    simp only [projected,CountTests.failure,Native.present,x.least (Varying.positive q z),
      Native.Pricing.Pass,Native.Pricing.full _ sim,Native.Pricing.same _ sim]
  rw [← eq]
  apply reports_of
  intro z k t
  change ¬ Native.Pricing.All (F z k) (Varying.positive q z) k t ↔ _
  simp only [Native.Pricing.All,CountTests.failure,not_forall,exists_prop]

theorem prices (L : Nat → Nat) :
    Reports (CountTests.condition pm pq (CountTests.table m q L)) (CountTests.residual m q L) :=
  CountTests.failure_eq m q L ▸ counts pm pq (CountTests.table m q L)

def unavailable (B : Library m q) : Many.Test m q := fun z k i t ↦
  ¬ ∃ a, OperationTrace.Works (B.entry z a) (height (expanded m q) z) k i t

theorem padded (B : Library m q) :
    Reports (Padded.Direct.Multiple.checkAll pm pq B) (unavailable B) := by
  have eq : projected (unavailable B) = unavailable B := by
    funext z k i t
    have sim := Survives.Focus.follows i t
    have x : OperationTrace.Same t (atSlot i t) := ⟨rfl,Phase.events sim.edits⟩
    simp only [projected,unavailable,OperationTrace.Works,sim.matches_iff,x.safe (Varying.positive _ _)]
  rw [← eq]
  apply reports_of
  intro z k t
  change ¬ OperationTrace.Multiple.All (B.entry z) (height (expanded m q) z) k t ↔ _
  simp only [OperationTrace.Multiple.All,unavailable,not_forall,exists_prop]

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
