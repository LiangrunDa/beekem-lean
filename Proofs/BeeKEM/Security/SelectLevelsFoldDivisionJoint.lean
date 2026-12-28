module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionSum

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

theorem Includes.focus (sub : Includes D u) {i : Slot (q z)} {t : Transcript (User (m z))}
    (pos : 1 ≤ k) (cap : k ≤ q z+2) (log : Timing.Actual t.dag t.log)
    (hit : Game.Accept k true t) (no : ¬ (D.rule z k).holds (atSlot i t)) :
    Screen.Accept k i.val t ∧ u z k i (atSlot i t) := by
  have weak := Survives.Focus.maps i t
  have real : Timing.Actual (atSlot i t).dag (atSlot i t).log :=
    Phase.actual_of_weakens weak log
  have ok : Game.Accept k true (atSlot i t) := ⟨Phase.weaken weak hit.1,hit.2⟩
  obtain ⟨a,scored,bad⟩ := sub pos cap real ⟨ok,no⟩
  obtain ⟨eq,mark⟩ := Survives.Focus.marked.mp scored.2
  obtain rfl : a = i := Fin.ext eq
  exact ⟨⟨hit,mark⟩,bad⟩

namespace Options

variable {F : Options m q}

def misses (F : Options m q) : Many.Test m q :=
  fun z k i t ↦ ∀ a, ¬ (F.rule z k a).holds (atSlot i t)

theorem excluded_iff (pq : PolyBound q) (F : Options m q) (z k : Nat) (t : Transcript (User (m z))) :
    excluded (F.condition pq) z k t ↔
      Game.Accept k true t ∧ ∃ i, F.misses z k i t := by
  change _ ∧ ¬ F.All z k t ↔ _
  simp only [All,misses,not_forall,not_exists]

def joint (F : Options m q) (U : F.Choices → Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ ∀ j, U j z k i (atSlot i t)

theorem includes (pq : PolyBound q) {U : F.Choices → Many.Test m q}
    (all : ∀ j, Includes (F.useOne j) (U j)) :
    Includes (F.condition pq) (F.joint U) := by
  intro z k pos cap t log bad
  obtain ⟨hit,i,no⟩ := (excluded_iff pq _ _ _ _).mp bad
  have both (j : F.Choices) := (all j).focus (i := i) pos cap log hit (no (j z))
  exact ⟨i,(both (fun z ↦ ⟨0,F.pos z⟩)).1,fun j ↦ (both j).2⟩

end Options

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
